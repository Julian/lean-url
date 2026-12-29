module

public import Url.Percent

@[expose] public section

namespace Url.Query

/-!
# Query String ({lit}`application/x-www-form-urlencoded`)

WHATWG URL Standard §5.1–§5.2 form-urlencoded parsing, serialization, and
{lit}`URLSearchParams`-compatible pair operations.
-/

/-- Decode a single {lit}`application/x-www-form-urlencoded` component per WHATWG URL Standard §5.1:
replace every {lit}`'+'` with {lit}`' '` and apply lossy UTF-8 percent-decoding. -/
def decodeComponent (s : String) : String :=
  let replaced := String.ofList (s.toList.map (fun c => if c == '+' then ' ' else c))
  percentDecodeLossy replaced

/-- Encode a single {lit}`application/x-www-form-urlencoded` component per WHATWG URL Standard §5.2:
encode ASCII space ({lit}`0x20`) as {lit}`'+'` and percent-encode all bytes in the
{name}`EncodeSet.formUrlencoded` set. -/
def encodeComponent (s : String) : String :=
  let rec go (cs : List Char) (acc : List Char) : String :=
    match cs with
    | [] => String.ofList acc.reverse
    | c :: rest =>
      if c == ' ' then
        go rest ('+' :: acc)
      else if c.toNat < 128 then
        let b := UInt8.ofNat c.toNat
        if shouldPercentEncode .formUrlencoded b then
          let hi := hexCharUpper (b.toNat / 16)
          let lo := hexCharUpper (b.toNat % 16)
          go rest (lo :: hi :: '%' :: acc)
        else
          go rest (c :: acc)
      else
        let encoded := (utf8EncodeChar c).foldl (fun a b =>
          let hi := hexCharUpper (b.toNat / 16)
          let lo := hexCharUpper (b.toNat % 16)
          lo :: hi :: '%' :: a) acc
        go rest encoded
  go s.toList []

/-- Split a character list on every occurrence of {lit}`'&'`. -/
def splitAmpersand (cs : List Char) : List (List Char) :=
  let rec go (cur : List Char) (acc : List (List Char)) : List Char → List (List Char)
    | [] => (cur.reverse :: acc).reverse
    | '&' :: rest => go [] (cur.reverse :: acc) rest
    | c :: rest => go (c :: cur) acc rest
  go [] [] cs

/-- Split a character list at the first {lit}`'='` into {lit}`(name, value)`. -/
def splitFirstEquals (cs : List Char) : String × String :=
  let rec go (before : List Char) : List Char → String × String
    | [] => (String.ofList before.reverse, "")
    | '=' :: rest => (String.ofList before.reverse, String.ofList rest)
    | c :: rest => go (c :: before) rest
  go [] cs

/-- Parse an {lit}`application/x-www-form-urlencoded` query string (without leading {lit}`'?'`)
into key-value pairs per WHATWG URL Standard §5.1. -/
def parse (query : String) : List (String × String) :=
  let segments := splitAmpersand query.toList
  segments.filterMap fun seg =>
    if seg.isEmpty then none
    else
      let (rawName, rawValue) := splitFirstEquals seg
      some (decodeComponent rawName, decodeComponent rawValue)

/-- Serialize key-value pairs into an {lit}`application/x-www-form-urlencoded` query string
per WHATWG URL Standard §5.2. -/
def serialize (pairs : List (String × String)) : String :=
  joinStrings "&" (pairs.map fun (k, v) => encodeComponent k ++ "=" ++ encodeComponent v)

/-- Return the value of the first pair matching {lit}`key`, if any. -/
def get? (pairs : List (String × String)) (key : String) : Option String :=
  match pairs.find? (fun p => p.1 == key) with
  | some (_, v) => some v
  | none => none

/-- Return all values matching {lit}`key`, in order. -/
def getAll (pairs : List (String × String)) (key : String) : List String :=
  pairs.filterMap (fun (k, v) => if k == key then some v else none)

/-- Append a {lit}`(key, value)` pair to the end of the query list. -/
def appendPair (pairs : List (String × String)) (key value : String) : List (String × String) :=
  pairs ++ [(key, value)]

/-- Set {lit}`key` to {lit}`value`: replace the first matching pair and remove any subsequent
duplicates, or append {lit}`(key, value)` if {lit}`key` is not present. -/
def setPair (pairs : List (String × String)) (key value : String) : List (String × String) :=
  let rec go (found : Bool) (acc : List (String × String)) :
      List (String × String) → List (String × String)
    | [] =>
      if found then acc.reverse
      else ((key, value) :: acc).reverse
    | (k, v) :: rest =>
      if k == key then
        if found then go true acc rest
        else go true ((key, value) :: acc) rest
      else
        go found ((k, v) :: acc) rest
  go false [] pairs

/-- Remove all pairs matching {lit}`key` from the query list. -/
def removeKey (pairs : List (String × String)) (key : String) : List (String × String) :=
  pairs.filter (fun p => p.1 != key)

end Url.Query
