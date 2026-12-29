module

public import Url.Error

@[expose] public section

namespace Url.Punycode

/-!
# RFC 3492 Punycode Encoding & Decoding

Pure, total RFC 3492 Bootstring / Punycode encoder and decoder with explicit
overflow checks and IDNA ACE ({lit}`xn--`) label helpers.
-/

/-- Bootstring base ({lit}`36`). -/
def base : Nat := 36

/-- Bootstring minimum threshold ({lit}`1`). -/
def tmin : Nat := 1

/-- Bootstring maximum threshold ({lit}`26`). -/
def tmax : Nat := 26

/-- Bootstring skew ({lit}`38`). -/
def skew : Nat := 38

/-- Bootstring damp factor ({lit}`700`). -/
def damp : Nat := 700

/-- Bootstring initial bias ({lit}`72`). -/
def initialBias : Nat := 72

/-- Bootstring initial code point ({lit}`128`). -/
def initialN : Nat := 128

/-- Maximum 32-bit unsigned integer bound used to guard against Punycode overflow. -/
def maxU32 : Nat := 0xFFFFFFFF

/-- Return whether every character in a string is an ASCII code point ({lit}`< 128`). -/
def isAscii (s : String) : Bool :=
  s.toList.all (fun c => c.toNat < 128)

/-- RFC 3492 §5 threshold function {lit}`t(k, bias)`. -/
def threshold (k bias : Nat) : Nat :=
  if k ≤ bias + tmin then tmin
  else if k ≥ bias + tmax then tmax
  else k - bias

/-- RFC 3492 §5 encode a base-36 digit ({lit}`0`..{lit}`35`) to {lit}`a-z` / {lit}`0-9`. -/
def encodeDigit (d : Nat) : Char :=
  if d < 26 then Char.ofNat ('a'.toNat + d)
  else Char.ofNat ('0'.toNat + (d - 26))

/-- RFC 3492 §5 decode an ASCII base-36 digit ({lit}`a-z`, {lit}`A-Z`, {lit}`0-9`) to {lit}`0`..{lit}`35`. -/
def decodeDigit (c : Char) : Option Nat :=
  if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat + 26)
  else none

/-- RFC 3492 §6.1 bias adaptation function. -/
def adapt (delta numPoints : Nat) (firstTime : Bool) : Nat :=
  let d := if firstTime then delta / damp else delta / 2
  let d := d + d / numPoints
  let limit := ((base - tmin) * tmax) / 2
  let rec loop (fuel : Nat) (d k : Nat) : Nat :=
    match fuel with
    | 0 => k + ((base - tmin + 1) * d) / (d + skew)
    | fuel' + 1 =>
      if d > limit then
        loop fuel' (d / (base - tmin)) (k + base)
      else
        k + ((base - tmin + 1) * d) / (d + skew)
  loop (d + 1) d 0

/-- Encode a generalized variable-length integer per RFC 3492 §6.3, prepending to a reversed accumulator. -/
def encodeVarInt (q0 bias : Nat) (acc : List Char) : List Char :=
  let rec go (fuel : Nat) (q k : Nat) (out : List Char) : List Char :=
    match fuel with
    | 0 => out
    | fuel' + 1 =>
      let t := threshold k bias
      if q < t then
        encodeDigit q :: out
      else
        let rem := (q - t) % (base - t)
        let nextQ := (q - t) / (base - t)
        go fuel' nextQ (k + base) (encodeDigit (t + rem) :: out)
  go (q0 + 1) q0 base acc

/-- Find the smallest code point in {lit}`cps` that is at least {lit}`n`. -/
def findMinGe (n : Nat) (cps : List Nat) : Option Nat :=
  cps.foldl (fun acc cp =>
    if cp ≥ n then
      match acc with
      | none => some cp
      | some best => some (min best cp)
    else acc) none

/-- Encode a Unicode string into raw RFC 3492 Punycode (without the {lit}`xn--` prefix). -/
def encode (input : String) : Except ParseError String :=
  let chars := input.toList
  let codePoints := chars.map Char.toNat
  let total := codePoints.length
  let basics := chars.filter (fun c => c.toNat < 128)
  let b := basics.length
  let initOut := if b > 0 then '-' :: basics.reverse else basics.reverse
  let rec processPoints (cps : List Nat) (n h delta bias : Nat) (out : List Char) :
      Except ParseError (Nat × Nat × Nat × List Char) :=
    match cps with
    | [] => .ok (h, delta, bias, out)
    | c :: rest =>
      if c < n then
        if delta ≥ maxU32 then .error .overflow
        else processPoints rest n h (delta + 1) bias out
      else if c == n then
        let out' := encodeVarInt delta bias out
        let bias' := adapt delta (h + 1) (h == b)
        processPoints rest n (h + 1) 0 bias' out'
      else
        processPoints rest n h delta bias out
  let rec outerLoop (fuel : Nat) (n h delta bias : Nat) (out : List Char) :
      Except ParseError String :=
    if h ≥ total then
      .ok (String.ofList out.reverse)
    else
      match fuel with
      | 0 => .error .idnaError
      | fuel' + 1 =>
        match findMinGe n codePoints with
        | none => .error .idnaError
        | some m =>
          let step := m - n
          let delta1 := delta + step * (h + 1)
          if delta1 > maxU32 then
            .error .overflow
          else
            match processPoints codePoints m h delta1 bias out with
            | .error e => .error e
            | .ok (h', delta2, bias', out') =>
              if delta2 ≥ maxU32 then .error .overflow
              else outerLoop fuel' (m + 1) h' (delta2 + 1) bias' out'
  outerLoop (total + 1) initialN b 0 initialBias initOut

/-- Split a Punycode character list at the last {lit}`'-'` delimiter into basic and extended parts. -/
def splitLastDelimiter (cs : List Char) : List Char × List Char :=
  let rec findLast (idx : Nat) (last? : Option Nat) : List Char → Option Nat
    | [] => last?
    | c :: rest => findLast (idx + 1) (if c == '-' then some idx else last?) rest
  match findLast 0 none cs with
  | none => ([], cs)
  | some idx => (cs.take idx, cs.drop (idx + 1))

/-- Decode a raw RFC 3492 Punycode string (without the {lit}`xn--` prefix) into Unicode. -/
def decode (input : String) : Except ParseError String :=
  if !isAscii input then
    .error .idnaError
  else
    let (basicChars, extendedChars) := splitLastDelimiter input.toList
    let rec readVarInt (i w k bias : Nat) :
        List Char → Except ParseError (Nat × List Char)
      | [] => .error .idnaError
      | c :: rest =>
        match decodeDigit c with
        | none => .error .idnaError
        | some digit =>
          let i' := i + digit * w
          if i' > maxU32 then
            .error .overflow
          else
            let t := threshold k bias
            if digit < t then
              .ok (i', rest)
            else
              let w' := w * (base - t)
              if w' > maxU32 then
                .error .overflow
              else
                readVarInt i' w' (k + base) bias rest
    let rec outerLoop (fuel : Nat) (n i bias : Nat) (output : Array Char)
        (ext : List Char) : Except ParseError String :=
      match ext with
      | [] => .ok (String.ofList output.toList)
      | _ =>
        match fuel with
        | 0 => .error .idnaError
        | fuel' + 1 =>
          let oldi := i
          match readVarInt i 1 base bias ext with
          | .error e => .error e
          | .ok (i', rest) =>
            let outLen := output.size + 1
            let bias' := adapt (i' - oldi) outLen (oldi == 0)
            let inc := i' / outLen
            if inc > 0x10FFFF || n + inc > 0x10FFFF then
              .error .idnaError
            else
              let n' := n + inc
              if 0xD800 ≤ n' && n' ≤ 0xDFFF then
                .error .idnaError
              else
                let pos := i' % outLen
                let ch := Char.ofNat n'
                let output' := (output.extract 0 pos).push ch ++ output.extract pos output.size
                outerLoop fuel' n' (pos + 1) bias' output' rest
    outerLoop (extendedChars.length + 1) initialN 0 initialBias basicChars.toArray extendedChars

/-- Return whether a label begins with the case-insensitive IDNA ACE prefix {lit}`xn--`. -/
def hasAcePrefix (label : String) : Bool :=
  match label.toList with
  | x :: n :: '-' :: '-' :: _ =>
    (x == 'x' || x == 'X') && (n == 'n' || n == 'N')
  | _ => false

/-- Encode a single domain label to ASCII, applying {lit}`xn--` Punycode only if non-ASCII. -/
def encodeLabel (label : String) : Except ParseError String :=
  if isAscii label then
    .ok label
  else do
    let encoded ← encode label
    .ok ("xn--" ++ encoded)

/-- Decode a single domain label from {lit}`xn--` Punycode to Unicode if it has the ACE prefix. -/
def decodeLabel (label : String) : Except ParseError String :=
  if hasAcePrefix label then
    decode (String.ofList (label.toList.drop 4))
  else
    .ok label

end Url.Punycode
