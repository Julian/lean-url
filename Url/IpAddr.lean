module

public import Url.Error
public import Url.Percent

@[expose] public section

namespace Url

/-!
# IPv4 and IPv6 Address Parsing & Formatting

Strict RFC 3986 §3.2.2 IPv4 parsing, WHATWG URL Standard §3.5.3–§3.5.5 IPv4 and
IPv6 parsing, and canonical RFC 5952 / WHATWG §3.6 IPv6 formatting.
-/

/-- Strictly split a string on every occurrence of a separator character, preserving empty segments. -/
def splitOnChar (s : String) (sep : Char) : List String :=
  let rec go (cur : List Char) (acc : List String) : List Char → List String
    | [] => (String.ofList cur.reverse :: acc).reverse
    | c :: rest =>
      if c == sep then
        go [] (String.ofList cur.reverse :: acc) rest
      else
        go (c :: cur) acc rest
  go [] [] s.toList

/-- Format a nibble ({lit}`0`..{lit}`15`) as a lowercase ASCII hexadecimal character. -/
def hexCharLower (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

/-- An IPv4 address represented as four octets ({lit}`a.b.c.d`). -/
@[ext] structure Ipv4Addr where
  /-- First (most significant) octet. -/
  a : UInt8
  /-- Second octet. -/
  b : UInt8
  /-- Third octet. -/
  c : UInt8
  /-- Fourth (least significant) octet. -/
  d : UInt8
  deriving Repr, DecidableEq, BEq, Hashable, Inhabited

namespace Ipv4Addr

/-- Convert an {name}`Ipv4Addr` to its big-endian 32-bit unsigned integer value. -/
def toUInt32 (ip : Ipv4Addr) : UInt32 :=
  (ip.a.toUInt32 <<< 24) ||| (ip.b.toUInt32 <<< 16) ||| (ip.c.toUInt32 <<< 8) ||| ip.d.toUInt32

/-- Construct an {name}`Ipv4Addr` from a big-endian 32-bit unsigned integer value. -/
def ofUInt32 (n : UInt32) : Ipv4Addr :=
  { a := (n >>> 24).toUInt8
    b := (n >>> 16).toUInt8
    c := (n >>> 8).toUInt8
    d := n.toUInt8 }

/-- Format an {name}`Ipv4Addr` in canonical dotted-decimal notation. -/
def format (ip : Ipv4Addr) : String :=
  natToDecString ip.a.toNat ++ "." ++ natToDecString ip.b.toNat ++ "." ++
  natToDecString ip.c.toNat ++ "." ++ natToDecString ip.d.toNat

instance : ToString Ipv4Addr := ⟨Ipv4Addr.format⟩

instance : Ord Ipv4Addr where
  compare a b := compare a.toUInt32 b.toUInt32

/-- Parse a single strict RFC 3986 §3.2.2 decimal octet ({lit}`0`..{lit}`255`, no leading zeros). -/
def parseStrictOctet (s : String) : Option UInt8 :=
  match s.toList with
  | [] => none
  | ['0'] => some 0
  | '0' :: _ => none
  | cs =>
    if cs.length > 3 then none
    else
      let rec go (acc : Nat) : List Char → Option UInt8
        | [] => if acc ≤ 255 then some (UInt8.ofNat acc) else none
        | c :: rest =>
          if isAsciiDigit c then
            go (acc * 10 + (c.toNat - '0'.toNat)) rest
          else
            none
      go 0 cs

/-- Parse a strict RFC 3986 §3.2.2 IPv4 address (four decimal octets without leading zeros). -/
def parseStrict (s : String) : Except ParseError Ipv4Addr :=
  match splitOnChar s '.' with
  | [p0, p1, p2, p3] =>
    match parseStrictOctet p0, parseStrictOctet p1, parseStrictOctet p2, parseStrictOctet p3 with
    | some a, some b, some c, some d => .ok { a, b, c, d }
    | _, _, _, _ => .error .invalidIpv4Address
  | _ => .error .invalidIpv4Address

/-- Parse a single IPv4 number per WHATWG URL Standard §3.5.4 (decimal, {lit}`0`-octal, or {lit}`0x`-hex).
Saturates the accumulator at {lit}`0x100000000` once exceeded while still validating all remaining
digits in linear time. -/
def parseNumber (s : String) : Option Nat :=
  let satLimit : Nat := 0x100000000
  let rec goHex (acc : Nat) : List Char → Option Nat
    | [] => some acc
    | c :: cs =>
      match hexDigitVal c with
      | some v =>
        let next := if acc ≥ satLimit then satLimit else min satLimit (acc * 16 + v.toNat)
        goHex next cs
      | none => none
  let rec goOct (acc : Nat) : List Char → Option Nat
    | [] => some acc
    | c :: cs =>
      if '0' ≤ c && c ≤ '7' then
        let next := if acc ≥ satLimit then satLimit else min satLimit (acc * 8 + (c.toNat - '0'.toNat))
        goOct next cs
      else
        none
  let rec goDec (acc : Nat) : List Char → Option Nat
    | [] => some acc
    | c :: cs =>
      if isAsciiDigit c then
        let next := if acc ≥ satLimit then satLimit else min satLimit (acc * 10 + (c.toNat - '0'.toNat))
        goDec next cs
      else
        none
  match s.toList with
  | [] => none
  | '0' :: x :: rest =>
    if x == 'x' || x == 'X' then
      match rest with
      | [] => some 0
      | _ => goHex 0 rest
    else
      goOct 0 (x :: rest)
  | cs => goDec 0 cs

/-- WHATWG URL Standard §3.5.3 ends-in-a-number checker. -/
def endsInNumber (s : String) : Bool :=
  let parts := splitOnChar s '.'
  let parts :=
    match parts.reverse with
    | "" :: rest =>
      if rest.isEmpty then parts
      else rest.reverse
    | _ => parts
  match parts.reverse with
  | [] => false
  | last :: _ =>
    if !last.isEmpty && last.toList.all isAsciiDigit then
      true
    else
      (parseNumber last).isSome

/-- Parse an IPv4 address per WHATWG URL Standard §3.5.4. -/
def parseWhatwg (s : String) : Except ParseError Ipv4Addr :=
  let parts := splitOnChar s '.'
  let parts :=
    match parts.reverse with
    | "" :: rest =>
      if rest.isEmpty then parts
      else rest.reverse
    | _ => parts
  if parts.isEmpty || parts.length > 4 then
    .error .invalidIpv4Address
  else
    let rec parseAll : List String → Option (List Nat)
      | [] => some []
      | p :: ps =>
        match parseNumber p, parseAll ps with
        | some n, some ns => some (n :: ns)
        | _, _ => none
    match parseAll parts with
    | none => .error .invalidIpv4Address
    | some numbers =>
      match numbers.reverse with
      | [] => .error .invalidIpv4Address
      | last :: revInit =>
        let init := revInit.reverse
        if init.any (fun n => n > 255) then
          .error .invalidIpv4Address
        else if last ≥ 256 ^ (5 - numbers.length) then
          .error .invalidIpv4Address
        else
          let rec combine (counter : Nat) (acc : Nat) : List Nat → Nat
            | [] => acc
            | n :: rest => combine (counter + 1) (acc + n * 256 ^ (3 - counter)) rest
          let ipv4 := combine 0 last init
          .ok (ofUInt32 (UInt32.ofNat ipv4))

end Ipv4Addr

/-- An IPv6 address represented as eight 16-bit hexadecimal segments. -/
@[ext] structure Ipv6Addr where
  /-- Segment 0 (most significant 16 bits). -/
  s0 : UInt16
  /-- Segment 1. -/
  s1 : UInt16
  /-- Segment 2. -/
  s2 : UInt16
  /-- Segment 3. -/
  s3 : UInt16
  /-- Segment 4. -/
  s4 : UInt16
  /-- Segment 5. -/
  s5 : UInt16
  /-- Segment 6. -/
  s6 : UInt16
  /-- Segment 7 (least significant 16 bits). -/
  s7 : UInt16
  deriving Repr, DecidableEq, BEq, Hashable, Inhabited

namespace Ipv6Addr

/-- Convert an {name}`Ipv6Addr` to an 8-element array of 16-bit segments. -/
def toArray (ip : Ipv6Addr) : Array UInt16 :=
  #[ip.s0, ip.s1, ip.s2, ip.s3, ip.s4, ip.s5, ip.s6, ip.s7]

/-- Construct an {name}`Ipv6Addr` from an array of exactly 8 16-bit segments. -/
def ofArray? (arr : Array UInt16) : Option Ipv6Addr :=
  if h : arr.size = 8 then
    some {
      s0 := arr[0], s1 := arr[1], s2 := arr[2], s3 := arr[3],
      s4 := arr[4], s5 := arr[5], s6 := arr[6], s7 := arr[7]
    }
  else
    none

/-- Format a 16-bit segment in lowercase hexadecimal without leading zeros. -/
def formatPiece (v : UInt16) : String :=
  let n := v.toNat
  if n == 0 then "0"
  else
    let d3 := (n >>> 12) &&& 0xF
    let d2 := (n >>> 8) &&& 0xF
    let d1 := (n >>> 4) &&& 0xF
    let d0 := n &&& 0xF
    let digits := [d3, d2, d1, d0].dropWhile (· == 0)
    String.ofList (digits.map hexCharLower)

/-- Find the starting index of the first longest run of at least two consecutive zero segments. -/
def findCompressStart (pieces : Array UInt16) : Option Nat :=
  let rec go (i fuel : Nat) (bestStart : Option Nat) (bestLen : Nat)
      (curStart : Option Nat) (curLen : Nat) : Option Nat :=
    match fuel with
    | 0 => bestStart
    | fuel' + 1 =>
      if h : i < pieces.size then
        if pieces[i] == 0 then
          let cs := match curStart with | some s => s | none => i
          let cl := curLen + 1
          if cl > bestLen then
            go (i + 1) fuel' (some cs) cl (some cs) cl
          else
            go (i + 1) fuel' bestStart bestLen (some cs) cl
        else
          go (i + 1) fuel' bestStart bestLen none 0
      else
        bestStart
  go 0 pieces.size none 1 none 0

/-- Format an {name}`Ipv6Addr` per WHATWG URL Standard §3.6 and RFC 5952 (canonical lowercase
hexadecimal with a single {lit}`::` replacing the first longest run of at least two zero pieces). -/
def format (ip : Ipv6Addr) : String :=
  let pieces := ip.toArray
  let compress := findCompressStart pieces
  let rec go (i fuel : Nat) (ignore0 : Bool) (out : String) : String :=
    match fuel with
    | 0 => out
    | fuel' + 1 =>
      if h : i < pieces.size then
        let p := pieces[i]
        if ignore0 && p == 0 then
          go (i + 1) fuel' true out
        else
          let ignore0' := false
          if compress == some i then
            let sep := if i == 0 then "::" else ":"
            go (i + 1) fuel' true (out ++ sep)
          else
            let pieceStr := formatPiece p
            let out' := if i != 7 then out ++ pieceStr ++ ":" else out ++ pieceStr
            go (i + 1) fuel' ignore0' out'
      else
        out
  go 0 pieces.size false ""

instance : ToString Ipv6Addr := ⟨Ipv6Addr.format⟩

instance : Ord Ipv6Addr where
  compare a b :=
    match compare a.s0 b.s0 with
    | .eq => match compare a.s1 b.s1 with
      | .eq => match compare a.s2 b.s2 with
        | .eq => match compare a.s3 b.s3 with
          | .eq => match compare a.s4 b.s4 with
            | .eq => match compare a.s5 b.s5 with
              | .eq => match compare a.s6 b.s6 with
                | .eq => compare a.s7 b.s7
                | ord => ord
              | ord => ord
            | ord => ord
          | ord => ord
        | ord => ord
      | ord => ord
    | ord => ord

/-- Parse an embedded IPv4 address inside an IPv6 literal per WHATWG URL Standard §3.5.5. -/
def parseEmbeddedIpv4 (chars : Array Char) (startPtr : Nat) (startPiece : Nat)
    (addr : Array UInt16) : Except ParseError (Array UInt16 × Nat) :=
  let rec parseDigits (ptr : Nat) (fuel : Nat) (ipv4Piece : Option Nat) :
      Except ParseError (Nat × Nat) :=
    match fuel with
    | 0 =>
      match ipv4Piece with
      | some v => .ok (v, ptr)
      | none => .error .invalidIpv6Address
    | fuel' + 1 =>
      match chars[ptr]? with
      | some c =>
        if isAsciiDigit c then
          let d := c.toNat - '0'.toNat
          match ipv4Piece with
          | none => parseDigits (ptr + 1) fuel' (some d)
          | some 0 => .error .invalidIpv6Address
          | some v =>
            let next := v * 10 + d
            if next > 255 then .error .invalidIpv6Address
            else parseDigits (ptr + 1) fuel' (some next)
        else
          match ipv4Piece with
          | some v => .ok (v, ptr)
          | none => .error .invalidIpv6Address
      | none =>
        match ipv4Piece with
        | some v => .ok (v, ptr)
        | none => .error .invalidIpv6Address
  let rec loop (ptr : Nat) (pieceIdx : Nat) (numbersSeen : Nat)
      (a : Array UInt16) (fuel : Nat) : Except ParseError (Array UInt16 × Nat) :=
    match fuel with
    | 0 =>
      if ptr < chars.size || numbersSeen != 4 then .error .invalidIpv6Address
      else .ok (a, pieceIdx)
    | fuel' + 1 =>
      if ptr ≥ chars.size then
        if numbersSeen != 4 then .error .invalidIpv6Address
        else .ok (a, pieceIdx)
      else
        let ptrRes : Except ParseError Nat :=
          if numbersSeen > 0 then
            if chars[ptr]? == some '.' && numbersSeen < 4 then .ok (ptr + 1)
            else .error .invalidIpv6Address
          else
            .ok ptr
        match ptrRes with
        | .error e => .error e
        | .ok ptr1 =>
          match chars[ptr1]? with
          | some c =>
            if !isAsciiDigit c then .error .invalidIpv6Address
            else
              match parseDigits ptr1 (chars.size - ptr1 + 1) none with
              | .error e => .error e
              | .ok (octet, ptr2) =>
                let cur := (a[pieceIdx]?.getD 0).toNat
                let updated := a.set! pieceIdx (UInt16.ofNat (cur * 256 + octet))
                let seen' := numbersSeen + 1
                let pieceIdx' := if seen' == 2 || seen' == 4 then pieceIdx + 1 else pieceIdx
                loop ptr2 pieceIdx' seen' updated fuel'
          | none => .error .invalidIpv6Address
  loop startPtr startPiece 0 addr (chars.size + 1)

/-- Parse an IPv6 address (without enclosing brackets) per WHATWG URL Standard §3.5.5. -/
def parse (input : String) : Except ParseError Ipv6Addr :=
  let chars := input.toList.toArray
  let initAddr : Array UInt16 := Array.replicate 8 0
  let startState : Except ParseError (Nat × Nat × Option Nat) :=
    if chars[0]? == some ':' then
      if chars[1]? != some ':' then .error .invalidIpv6Address
      else .ok (2, 1, some 1)
    else
      .ok (0, 0, none)
  match startState with
  | .error e => .error e
  | .ok (startPtr, startPiece, startCompress) =>
    let rec readHex (ptr : Nat) (val : Nat) (len : Nat) (fuel : Nat) : Nat × Nat × Nat :=
      match fuel with
      | 0 => (ptr, val, len)
      | fuel' + 1 =>
        if len ≥ 4 then (ptr, val, len)
        else
          match chars[ptr]? with
          | some c =>
            match hexDigitVal c with
            | some d => readHex (ptr + 1) (val * 16 + d.toNat) (len + 1) fuel'
            | none => (ptr, val, len)
          | none => (ptr, val, len)
    let rec mainLoop (ptr : Nat) (pieceIdx : Nat) (compress : Option Nat)
        (addr : Array UInt16) (fuel : Nat) :
        Except ParseError (Array UInt16 × Nat × Option Nat) :=
      match fuel with
      | 0 => .error .invalidIpv6Address
      | fuel' + 1 =>
        if ptr ≥ chars.size then
          .ok (addr, pieceIdx, compress)
        else if pieceIdx == 8 then
          .error .invalidIpv6Address
        else if chars[ptr]? == some ':' then
          if compress.isSome then .error .invalidIpv6Address
          else mainLoop (ptr + 1) (pieceIdx + 1) (some (pieceIdx + 1)) addr fuel'
        else
          let (ptr1, val, len) := readHex ptr 0 0 4
          match chars[ptr1]? with
          | some '.' =>
            if len == 0 then .error .invalidIpv6Address
            else
              let rewindPtr := ptr1 - len
              if pieceIdx > 6 then .error .invalidIpv6Address
              else
                match parseEmbeddedIpv4 chars rewindPtr pieceIdx addr with
                | .error e => .error e
                | .ok (addr', pieceIdx') => .ok (addr', pieceIdx', compress)
          | some ':' =>
            let ptr2 := ptr1 + 1
            if ptr2 ≥ chars.size then .error .invalidIpv6Address
            else
              let addr' := addr.set! pieceIdx (UInt16.ofNat val)
              mainLoop ptr2 (pieceIdx + 1) compress addr' fuel'
          | none =>
            let addr' := addr.set! pieceIdx (UInt16.ofNat val)
            .ok (addr', pieceIdx + 1, compress)
          | some _ => .error .invalidIpv6Address
    match mainLoop startPtr startPiece startCompress initAddr (chars.size + 2) with
    | .error e => .error e
    | .ok (addr, pieceIdx, compress) =>
      let finalAddr : Except ParseError (Array UInt16) :=
        match compress with
        | some comp =>
          let rec swapLoop (p : Nat) (swaps : Nat) (a : Array UInt16) (fuel : Nat) : Array UInt16 :=
            match fuel with
            | 0 => a
            | fuel' + 1 =>
              if p == 0 || swaps == 0 then a
              else
                let target := comp + swaps - 1
                let vp := a[p]?.getD 0
                let vt := a[target]?.getD 0
                let a' := (a.set! p vt).set! target vp
                swapLoop (p - 1) (swaps - 1) a' fuel'
          .ok (swapLoop 7 (pieceIdx - comp) addr 8)
        | none =>
          if pieceIdx != 8 then .error .invalidIpv6Address
          else .ok addr
      match finalAddr with
      | .error e => .error e
      | .ok arr =>
        match ofArray? arr with
        | some ip => .ok ip
        | none => .error .invalidIpv6Address

end Ipv6Addr

end Url
