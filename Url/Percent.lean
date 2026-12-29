module

@[expose] public section

namespace Url

/-!
# Percent-Encoding, ASCII Classification & Normalization

WHATWG URL Standard §1.3 percent-encode sets, UTF-8 percent-encoding and
decoding (both strict fallback and lossy U+FFFD replacement), RFC 3986 §3.5 /
RFC 6901 §6 fragment percent-encoding, and RFC 3986 §6.2.2.2 normalization.
-/

/-- Decode a single ASCII hexadecimal digit into its numeric value ({lit}`0`..{lit}`15`). -/
def hexDigitVal (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (UInt8.ofNat (c.toNat - '0'.toNat))
  else if 'a' ≤ c && c ≤ 'f' then some (UInt8.ofNat (c.toNat - 'a'.toNat + 10))
  else if 'A' ≤ c && c ≤ 'F' then some (UInt8.ofNat (c.toNat - 'A'.toNat + 10))
  else none

/-- Format a nibble ({lit}`0`..{lit}`15`) as an uppercase ASCII hexadecimal character. -/
def hexCharUpper (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('A'.toNat + (n - 10))

/-- Lowercase an ASCII uppercase letter ({lit}`'A'`..{lit}`'Z'`); leave all other characters unchanged. -/
def toAsciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- Lowercase all ASCII uppercase letters in a string. -/
def toAsciiLower (s : String) : String :=
  String.ofList (s.toList.map toAsciiLowerChar)

/-- Return whether a character is an ASCII alphabetic letter ({lit}`A-Z` or {lit}`a-z`). -/
def isAsciiAlpha (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

/-- Return whether a character is an ASCII decimal digit ({lit}`0-9`). -/
def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

/-- Return whether a character is an ASCII alphanumeric character. -/
def isAsciiAlphanum (c : Char) : Bool :=
  isAsciiAlpha c || isAsciiDigit c

/-- Return whether a character is an ASCII hexadecimal digit ({lit}`0-9`, {lit}`a-f`, {lit}`A-F`). -/
def isAsciiHexDigit (c : Char) : Bool :=
  isAsciiDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- Return whether a character is an ASCII tab or newline ({lit}`U+0009`, {lit}`U+000A`, {lit}`U+000D`). -/
def isAsciiTabOrNewline (c : Char) : Bool :=
  c == '\t' || c == '\n' || c == '\r'

/-- Return whether a character is a C0 control or ASCII space ({lit}`U+0000`..{lit}`U+0020`). -/
def isC0ControlOrSpace (c : Char) : Bool :=
  c.toNat ≤ 0x20

/-- Return whether a byte is an ASCII C0 control ({lit}`0x00`..{lit}`0x1F`). -/
def isC0ControlByte (b : UInt8) : Bool :=
  b ≤ 0x1F

/-- RFC 3986 §2.3 unreserved octet: {lit}`ALPHA / DIGIT / "-" / "." / "_" / "~"`. -/
def isUnreservedByte (b : UInt8) : Bool :=
  (0x41 ≤ b && b ≤ 0x5A) || (0x61 ≤ b && b ≤ 0x7A) ||
  (0x30 ≤ b && b ≤ 0x39) ||
  b == 0x2D || b == 0x2E || b == 0x5F || b == 0x7E

/-- Characters allowed unescaped in an RFC 3986 URI fragment (including {lit}`'/'` for JSON Pointer). -/
def isFragmentUnescaped (c : Char) : Bool :=
  isAsciiAlpha c || isAsciiDigit c ||
  c == '-' || c == '.' || c == '_' || c == '~' ||
  c == '!' || c == '$' || c == '&' || c == '\'' || c == '(' || c == ')' ||
  c == '*' || c == '+' || c == ',' || c == ';' || c == '=' ||
  c == ':' || c == '@' || c == '/' || c == '?'

/-- WHATWG URL Standard §1.3 and RFC 3986 percent-encode sets. -/
inductive EncodeSet where
  /-- C0 controls ({lit}`0x00`..{lit}`0x1F`) and bytes above {lit}`0x7E`. -/
  | c0Control
  /-- WHATWG fragment percent-encode set. -/
  | fragment
  /-- WHATWG query percent-encode set. -/
  | query
  /-- WHATWG special-query percent-encode set. -/
  | specialQuery
  /-- WHATWG path percent-encode set. -/
  | path
  /-- WHATWG userinfo percent-encode set. -/
  | userinfo
  /-- WHATWG component percent-encode set. -/
  | component
  /-- WHATWG {lit}`application/x-www-form-urlencoded` percent-encode set. -/
  | formUrlencoded
  /-- RFC 3986 §3.5 fragment percent-encode set. -/
  | rfc3986Fragment
  deriving Repr, DecidableEq, BEq

/-- Determine whether a single byte must be percent-encoded under the given {name}`EncodeSet`. -/
def shouldPercentEncode (es : EncodeSet) (b : UInt8) : Bool :=
  let c0 := isC0ControlByte b || b > 0x7E
  match es with
  | .c0Control => c0
  | .fragment =>
    c0 || b == 0x20 || b == 0x22 || b == 0x3C || b == 0x3E || b == 0x60
  | .query =>
    c0 || b == 0x20 || b == 0x22 || b == 0x23 || b == 0x3C || b == 0x3E
  | .specialQuery =>
    c0 || b == 0x20 || b == 0x22 || b == 0x23 || b == 0x27 || b == 0x3C || b == 0x3E
  | .path =>
    c0 || b == 0x20 || b == 0x22 || b == 0x23 || b == 0x3C || b == 0x3E ||
    b == 0x3F || b == 0x5E || b == 0x60 || b == 0x7B || b == 0x7D
  | .userinfo =>
    c0 || b == 0x20 || b == 0x22 || b == 0x23 || b == 0x2F || b == 0x3A ||
    b == 0x3B || b == 0x3C || b == 0x3D || b == 0x3E || b == 0x3F ||
    b == 0x40 || b == 0x5B || b == 0x5C || b == 0x5D || b == 0x5E ||
    b == 0x60 || b == 0x7B || b == 0x7C || b == 0x7D
  | .component =>
    c0 || b == 0x20 || b == 0x22 || b == 0x23 || b == 0x24 || b == 0x25 ||
    b == 0x26 || b == 0x2B || b == 0x2C || b == 0x2F || b == 0x3A ||
    b == 0x3B || b == 0x3C || b == 0x3D || b == 0x3E || b == 0x3F ||
    b == 0x40 || b == 0x5B || b == 0x5C || b == 0x5D || b == 0x5E ||
    b == 0x60 || b == 0x7B || b == 0x7C || b == 0x7D
  | .formUrlencoded =>
    !(b == 0x2A || b == 0x2D || b == 0x2E ||
      (0x30 ≤ b && b ≤ 0x39) ||
      (0x41 ≤ b && b ≤ 0x5A) ||
      b == 0x5F ||
      (0x61 ≤ b && b ≤ 0x7A))
  | .rfc3986Fragment =>
    !(b.toNat < 128 && isFragmentUnescaped (Char.ofNat b.toNat))

/-- Format a single byte as an uppercase percent-encoded escape ({lit}`%XX`). -/
def percentEncodeByte (b : UInt8) : String :=
  String.ofList ['%', hexCharUpper (b.toNat / 16), hexCharUpper (b.toNat % 16)]

/-- Percent-encode a byte array using the specified {name}`EncodeSet`. -/
def percentEncodeBytes (es : EncodeSet) (bytes : ByteArray) : String :=
  let rec go (i : Nat) (fuel : Nat) (acc : List Char) : String :=
    match fuel with
    | 0 => String.ofList acc.reverse
    | fuel' + 1 =>
      if h : i < bytes.size then
        let b := bytes[i]
        if shouldPercentEncode es b then
          let hi := hexCharUpper (b.toNat / 16)
          let lo := hexCharUpper (b.toNat % 16)
          go (i + 1) fuel' (lo :: hi :: '%' :: acc)
        else
          go (i + 1) fuel' (Char.ofNat b.toNat :: acc)
      else
        String.ofList acc.reverse
  go 0 bytes.size []

/-- Encode a single Unicode scalar value into its UTF-8 byte sequence (1 to 4 bytes). -/
def utf8EncodeChar (c : Char) : List UInt8 :=
  let n := c.toNat
  if n < 0x80 then
    [UInt8.ofNat n]
  else if n < 0x800 then
    [UInt8.ofNat (0xC0 ||| (n >>> 6)),
     UInt8.ofNat (0x80 ||| (n &&& 0x3F))]
  else if n < 0x10000 then
    [UInt8.ofNat (0xE0 ||| (n >>> 12)),
     UInt8.ofNat (0x80 ||| ((n >>> 6) &&& 0x3F)),
     UInt8.ofNat (0x80 ||| (n &&& 0x3F))]
  else
    [UInt8.ofNat (0xF0 ||| (n >>> 18)),
     UInt8.ofNat (0x80 ||| ((n >>> 12) &&& 0x3F)),
     UInt8.ofNat (0x80 ||| ((n >>> 6) &&& 0x3F)),
     UInt8.ofNat (0x80 ||| (n &&& 0x3F))]

/-- Join a list of strings with a separator string using a tail-recursive left fold. -/
def joinStrings (sep : String) : List String → String
  | [] => ""
  | x :: xs => xs.foldl (fun acc s => acc ++ sep ++ s) x

/-- Format an arbitrary natural number as a base-10 ASCII string. -/
def natToDecString (n : Nat) : String :=
  if n == 0 then "0"
  else
    let rec go (fuel : Nat) (k : Nat) (acc : List Char) : String :=
      match fuel with
      | 0 => String.ofList acc
      | fuel' + 1 =>
        if k == 0 then String.ofList acc
        else go fuel' (k / 10) (Char.ofNat ('0'.toNat + (k % 10)) :: acc)
    go (n + 1) n []

/-- Push the UTF-8 percent-encoded (or unescaped ASCII) representation of {lit}`c`
under the given {name}`EncodeSet` onto a reversed {lit}`List Char` accumulator. -/
def pushPercentEncodedChar (es : EncodeSet) (c : Char) (acc : List Char) : List Char :=
  if c.toNat < 128 then
    let b := UInt8.ofNat c.toNat
    if shouldPercentEncode es b then
      let hi := hexCharUpper (b.toNat / 16)
      let lo := hexCharUpper (b.toNat % 16)
      lo :: hi :: '%' :: acc
    else
      c :: acc
  else
    (utf8EncodeChar c).foldl (fun a b =>
      if shouldPercentEncode es b then
        let hi := hexCharUpper (b.toNat / 16)
        let lo := hexCharUpper (b.toNat % 16)
        lo :: hi :: '%' :: a
      else
        Char.ofNat b.toNat :: a) acc

/-- UTF-8 percent-encode a string using the specified {name}`EncodeSet`. -/
def percentEncode (es : EncodeSet) (s : String) : String :=
  let rec go (cs : List Char) (acc : List Char) : String :=
    match cs with
    | [] => String.ofList acc.reverse
    | c :: rest => go rest (pushPercentEncodedChar es c acc)
  go s.toList []

/-- UTF-8 percent-encode a single Unicode scalar value using the specified {name}`EncodeSet`. -/
def percentEncodeChar (es : EncodeSet) (c : Char) : String :=
  if c.toNat < 128 then
    let b := UInt8.ofNat c.toNat
    if shouldPercentEncode es b then percentEncodeByte b
    else String.singleton c
  else
    String.ofList (pushPercentEncodedChar es c []).reverse

/-- Percent-encode a string for use inside a URI fragment (RFC 3986 §3.5 / RFC 6901 §6). -/
def percentEncodeFragment (s : String) : String :=
  let rec go (cs : List Char) (acc : List Char) : String :=
    match cs with
    | [] => String.ofList acc.reverse
    | c :: rest =>
      if isFragmentUnescaped c && c.toNat < 128 then
        go rest (c :: acc)
      else
        let encoded := (utf8EncodeChar c).foldl (fun a b =>
          let hi := hexCharUpper (b.toNat / 16)
          let lo := hexCharUpper (b.toNat % 16)
          lo :: hi :: '%' :: a) acc
        go rest encoded
  go s.toList []

/-- Percent-decode a string into raw UTF-8 bytes per WHATWG URL Standard §1.3. -/
def percentDecodeBytes (s : String) : ByteArray :=
  let rec go (cs : List Char) (bytes : ByteArray) : ByteArray :=
    match cs with
    | [] => bytes
    | '%' :: h1 :: h2 :: rest =>
      match hexDigitVal h1, hexDigitVal h2 with
      | some v1, some v2 =>
        go rest (bytes.push (v1 * 16 + v2))
      | _, _ =>
        go (h1 :: h2 :: rest) (bytes.push 0x25)
    | c :: rest =>
      if c.toNat < 128 then
        go rest (bytes.push (UInt8.ofNat c.toNat))
      else
        let bytes' := (utf8EncodeChar c).foldl (fun bs b => bs.push b) bytes
        go rest bytes'
  go s.toList ByteArray.empty

/-- Percent-decode UTF-8 octets in a URL component, returning {lit}`none` on invalid UTF-8. -/
def percentDecodeUtf8? (s : String) : Option String :=
  String.fromUTF8? (percentDecodeBytes s)

/-- Percent-decode UTF-8 octets in a URL component, returning the original string on invalid UTF-8. -/
def percentDecode (s : String) : String :=
  match percentDecodeUtf8? s with
  | some decoded => decoded
  | none => s

/-- Decode UTF-8 bytes without BOM stripping, replacing ill-formed maximal subparts with {lit}`U+FFFD`. -/
def utf8DecodeLossy (bytes : ByteArray) : String :=
  let replacement : Char := Char.ofNat 0xFFFD
  let isCont (b : UInt8) : Bool := 0x80 ≤ b && b ≤ 0xBF
  let rec go (i : Nat) (fuel : Nat) (acc : List Char) : String :=
    match fuel with
    | 0 => String.ofList acc.reverse
    | fuel' + 1 =>
      if h0 : i < bytes.size then
        let b0 := bytes[i]
        if b0 ≤ 0x7F then
          go (i + 1) fuel' (Char.ofNat b0.toNat :: acc)
        else if 0xC2 ≤ b0 && b0 ≤ 0xDF then
          if h1 : i + 1 < bytes.size then
            let b1 := bytes[i + 1]
            if isCont b1 then
              let cp := ((b0.toNat &&& 0x1F) <<< 6) ||| (b1.toNat &&& 0x3F)
              go (i + 2) fuel' (Char.ofNat cp :: acc)
            else
              go (i + 1) fuel' (replacement :: acc)
          else
            go (i + 1) fuel' (replacement :: acc)
        else if 0xE0 ≤ b0 && b0 ≤ 0xEF then
          let b1Lo : UInt8 := if b0 == 0xE0 then 0xA0 else 0x80
          let b1Hi : UInt8 := if b0 == 0xED then 0x9F else 0xBF
          if h1 : i + 1 < bytes.size then
            let b1 := bytes[i + 1]
            if b1Lo ≤ b1 && b1 ≤ b1Hi then
              if h2 : i + 2 < bytes.size then
                let b2 := bytes[i + 2]
                if isCont b2 then
                  let cp :=
                    ((b0.toNat &&& 0x0F) <<< 12) |||
                    ((b1.toNat &&& 0x3F) <<< 6) |||
                    (b2.toNat &&& 0x3F)
                  go (i + 3) fuel' (Char.ofNat cp :: acc)
                else
                  go (i + 2) fuel' (replacement :: acc)
              else
                go (i + 2) fuel' (replacement :: acc)
            else
              go (i + 1) fuel' (replacement :: acc)
          else
            go (i + 1) fuel' (replacement :: acc)
        else if 0xF0 ≤ b0 && b0 ≤ 0xF4 then
          let b1Lo : UInt8 := if b0 == 0xF0 then 0x90 else 0x80
          let b1Hi : UInt8 := if b0 == 0xF4 then 0x8F else 0xBF
          if h1 : i + 1 < bytes.size then
            let b1 := bytes[i + 1]
            if b1Lo ≤ b1 && b1 ≤ b1Hi then
              if h2 : i + 2 < bytes.size then
                let b2 := bytes[i + 2]
                if isCont b2 then
                  if h3 : i + 3 < bytes.size then
                    let b3 := bytes[i + 3]
                    if isCont b3 then
                      let cp :=
                        ((b0.toNat &&& 0x07) <<< 18) |||
                        ((b1.toNat &&& 0x3F) <<< 12) |||
                        ((b2.toNat &&& 0x3F) <<< 6) |||
                        (b3.toNat &&& 0x3F)
                      go (i + 4) fuel' (Char.ofNat cp :: acc)
                    else
                      go (i + 3) fuel' (replacement :: acc)
                  else
                    go (i + 3) fuel' (replacement :: acc)
                else
                  go (i + 2) fuel' (replacement :: acc)
              else
                go (i + 2) fuel' (replacement :: acc)
            else
              go (i + 1) fuel' (replacement :: acc)
          else
            go (i + 1) fuel' (replacement :: acc)
        else
          go (i + 1) fuel' (replacement :: acc)
      else
        String.ofList acc.reverse
  go 0 bytes.size []

/-- Percent-decode UTF-8 octets with WHATWG lossy UTF-8 decoding (replacing invalid sequences with {lit}`U+FFFD`). -/
def percentDecodeLossy (s : String) : String :=
  utf8DecodeLossy (percentDecodeBytes s)

/-- Tail-recursive worker for RFC 3986 §6.2.2.2 percent-encoding normalization. -/
def normalizePercentCharsGo (lowercaseHost : Bool) (acc : List Char) : List Char → List Char
  | [] => acc.reverse
  | '%' :: h1 :: h2 :: rest =>
    match hexDigitVal h1, hexDigitVal h2 with
    | some v1, some v2 =>
      let b : UInt8 := v1 * 16 + v2
      if isUnreservedByte b then
        let c := Char.ofNat b.toNat
        let c' := if lowercaseHost then toAsciiLowerChar c else c
        normalizePercentCharsGo lowercaseHost (c' :: acc) rest
      else
        normalizePercentCharsGo lowercaseHost
          (hexCharUpper v2.toNat :: hexCharUpper v1.toNat :: '%' :: acc) rest
    | _, _ =>
      normalizePercentCharsGo lowercaseHost ('%' :: acc) (h1 :: h2 :: rest)
  | c :: rest =>
    let c' := if lowercaseHost then toAsciiLowerChar c else c
    normalizePercentCharsGo lowercaseHost (c' :: acc) rest

/-- Normalize percent-encodings per RFC 3986 §6.2.2.2: decode percent-encoded unreserved octets
and uppercase hex digits in remaining percent-escapes. When {lit}`lowercaseHost` is true, also
lowercase ASCII letters (both literal and decoded unreserved), keeping escape hex uppercase. -/
def normalizePercentChars (lowercaseHost : Bool) (cs : List Char) : List Char :=
  normalizePercentCharsGo lowercaseHost [] cs

/-- Normalize percent-encodings in a string per RFC 3986 §6.2.2.2. -/
def normalizePercent (s : String) (lowercaseHost : Bool := false) : String :=
  String.ofList (normalizePercentChars lowercaseHost s.toList)

end Url
