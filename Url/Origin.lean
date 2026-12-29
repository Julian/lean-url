module

public import Url.Host

@[expose] public section

namespace Url

/-!
# URL Origins & Special Schemes

WHATWG URL Standard §4.7 origin representation, special scheme classification,
default ports, and HTML Standard §7.5 ASCII origin serialization.
-/

/-- Return the default port for a special scheme (which must already be lowercase ASCII),
or {lit}`none` for schemes without a default port (including {lit}`file`). -/
def defaultPortForScheme : String → Option UInt16
  | "http" => some 80
  | "https" => some 443
  | "ws" => some 80
  | "wss" => some 443
  | "ftp" => some 21
  | _ => none

/-- Return whether a lowercase scheme is a WHATWG special scheme
({lit}`http`, {lit}`https`, {lit}`ws`, {lit}`wss`, {lit}`ftp`, or {lit}`file`). -/
def isSpecialScheme : String → Bool
  | "http" | "https" | "ws" | "wss" | "ftp" | "file" => true
  | _ => false

/-- The security origin of a URL per WHATWG URL Standard §4.7. -/
inductive Origin where
  /-- A tuple origin consisting of a scheme, host, and effective port. -/
  | tuple (scheme : String) (host : Host) (port : UInt16)
  /-- A unique opaque origin (serializes as {lit}`"null"`). -/
  | opaque
  deriving Repr, DecidableEq, BEq, Hashable, Inhabited

/-- Return whether an {name}`Origin` is a tuple origin (as opposed to an opaque origin). -/
def Origin.isTuple : Origin → Bool
  | .tuple _ _ _ => true
  | .opaque => false

/-- Compute the ASCII serialization of an {name}`Origin` per HTML Standard §7.5.
Opaque origins serialize to {lit}`"null"`; tuple origins omit the port when it matches
the scheme's default port. -/
def Origin.asciiSerialization : Origin → String
  | .opaque => "null"
  | .tuple scheme host port =>
    if defaultPortForScheme scheme == some port then
      scheme ++ "://" ++ host.format
    else
      scheme ++ "://" ++ host.format ++ ":" ++ natToDecString port.toNat

instance : ToString Origin := ⟨Origin.asciiSerialization⟩

instance : Ord Origin where
  compare a b :=
    match a, b with
    | .tuple s1 h1 p1, .tuple s2 h2 p2 =>
      match compare s1 s2 with
      | .eq =>
        match compare h1 h2 with
        | .eq => compare p1 p2
        | ord => ord
      | ord => ord
    | .tuple _ _ _, .opaque => .lt
    | .opaque, .tuple _ _ _ => .gt
    | .opaque, .opaque => .eq

end Url
