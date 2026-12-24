import Codd.Core

namespace Codd.Codec

open Codd.Core

/-- Structured error returned when decoding a SQL row or refined domain value fails. -/
structure DecodeError where
  column  : String
  message : String
  deriving DecidableEq, Repr, BEq

instance : ToString DecodeError where
  toString e := s!"DecodeError(column := {e.column}, message := {e.message})"

/-- Bidirectional codec between a dialect's base Lean type `d.toLean ty` and a domain type `α`. -/
class Codec (d : Dialect) (ty : d.Ty) (α : Type) where
  encode : α → d.toLean ty
  decode : d.toLean ty → Except String α

instance (priority := low) {d : Dialect} {ty : d.Ty} : Codec d ty (d.toLean ty) where
  encode := id
  decode := .ok

/-- Decodes a full row of `d.Wire` values for a table `t` into a domain record `Rec`. -/
class RowCodec (d : Dialect) (t : Table d) (Rec : Type) where
  decodeRecord : List d.Wire → Except DecodeError Rec

end Codd.Codec
