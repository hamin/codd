import Codd.Codec.Basic
import Codd.Dialect

namespace Codd.Codec

open Codd.Core Codd.Dialect

/-- Strictly positive monetary amount in cents (`val > 0`). -/
structure PositiveCents where
  val : Int
  pos : val > 0
  deriving DecidableEq, Repr

def PositiveCents.mk? (n : Int) : Except String PositiveCents :=
  if h : n > 0 then .ok ⟨n, h⟩
  else .error s!"PositiveCents must be > 0, got {n}"

/-- Validated email address containing `@`. -/
structure Email where
  raw   : String
  valid : raw.contains '@' = true
  deriving DecidableEq, Repr

def Email.mk? (s : String) : Except String Email :=
  if h : s.contains '@' = true then .ok ⟨s, h⟩
  else .error s!"invalid Email (missing '@'): '{s}'"

/-- Non-empty text string. -/
structure NonEmptyText where
  raw      : String
  nonEmpty : raw.isEmpty = false
  deriving DecidableEq, Repr

def NonEmptyText.mk? (s : String) : Except String NonEmptyText :=
  if h : s.isEmpty = false then .ok ⟨s, h⟩
  else .error "NonEmptyText must not be empty"

/-! ### Codec Instances for `Postgres`, `Sqlite`, and `AnsiSql` -/

instance : Codec Postgres .int4 PositiveCents where
  encode c := c.val
  decode n := PositiveCents.mk? n

instance : Codec Postgres .int8 PositiveCents where
  encode c := c.val
  decode n := PositiveCents.mk? n

instance : Codec Sqlite .integer PositiveCents where
  encode c := c.val
  decode n := PositiveCents.mk? n

instance {std : SqlStandard} : Codec (AnsiSql std) .int PositiveCents where
  encode c := c.val
  decode n := PositiveCents.mk? n

instance : Codec Postgres .text Email where
  encode e := e.raw
  decode s := Email.mk? s

instance : Codec Sqlite .text Email where
  encode e := e.raw
  decode s := Email.mk? s

instance {std : SqlStandard} : Codec (AnsiSql std) .text Email where
  encode e := e.raw
  decode s := Email.mk? s

instance : Codec Postgres .text NonEmptyText where
  encode t := t.raw
  decode s := NonEmptyText.mk? s

instance : Codec Sqlite .text NonEmptyText where
  encode t := t.raw
  decode s := NonEmptyText.mk? s

instance {std : SqlStandard} : Codec (AnsiSql std) .text NonEmptyText where
  encode t := t.raw
  decode s := NonEmptyText.mk? s

end Codd.Codec
