import Codd.Core

namespace Codd.Dialect

open Codd.Core

/-- PostgreSQL column types. Users can extend via `Sum PgTy CustomTy` if needed. -/
inductive PgTy where
  | int4
  | int8
  | numeric
  | text
  | bool
  | timestamptz
  | uuid
  | bytea
  | json
  | jsonb
  deriving DecidableEq, Repr, BEq

namespace PgTy

/-- Standard PostgreSQL wire type OIDs (shared by `libpq` and pure-Lean wire drivers). -/
def oid : PgTy → UInt32
  | .bool        => 16
  | .bytea       => 17
  | .int8        => 20
  | .int4        => 23
  | .text        => 25
  | .json        => 114
  | .timestamptz => 1184
  | .numeric     => 1700
  | .uuid        => 2950
  | .jsonb       => 3802

abbrev toLean : PgTy → Type
  | .int4        => Int
  | .int8        => Int
  | .numeric     => String
  | .text        => String
  | .bool        => Bool
  | .timestamptz => String
  | .uuid        => String
  | .bytea       => ByteArray
  | .json        => String
  | .jsonb       => String

def toSql : PgTy → String
  | .int4        => "INT4"
  | .int8        => "INT8"
  | .numeric     => "NUMERIC"
  | .text        => "TEXT"
  | .bool        => "BOOLEAN"
  | .timestamptz => "TIMESTAMPTZ"
  | .uuid        => "UUID"
  | .bytea       => "BYTEA"
  | .json        => "JSON"
  | .jsonb       => "JSONB"

end PgTy

/--
Pure-Lean PostgreSQL wire cell representation carrying PostgreSQL type OIDs.
Transport-agnostic: consumed by both `Codd.Driver.Postgres` (`libpq`) and any
future pure-Lean PostgreSQL v3 wire-protocol driver.
-/
inductive PgWire where
  | text   (oid : UInt32) (val : String)
  | binary (oid : UInt32) (val : ByteArray)
  | null   (oid : UInt32 := 0)

instance : Repr PgWire where
  reprPrec
    | .text oid v,   _ => s!"PgWire.text({oid}, {repr v})"
    | .binary oid v, _ => s!"PgWire.binary({oid}, <{v.size} bytes>)"
    | .null oid,     _ => s!"PgWire.null({oid})"

def PgTy.encode : (ty : PgTy) → ty.toLean → PgWire
  | .int4,        v => .text PgTy.int4.oid (toString v)
  | .int8,        v => .text PgTy.int8.oid (toString v)
  | .numeric,     v => .text PgTy.numeric.oid v
  | .text,        v => .text PgTy.text.oid v
  | .bool,        v => .text PgTy.bool.oid (if v then "true" else "false")
  | .timestamptz, v => .text PgTy.timestamptz.oid v
  | .uuid,        v => .text PgTy.uuid.oid v
  | .bytea,       v => .binary PgTy.bytea.oid v
  | .json,        v => .text PgTy.json.oid v
  | .jsonb,       v => .text PgTy.jsonb.oid v

def PgTy.decode : (ty : PgTy) → PgWire → Except String ty.toLean
  | .int4, .text _ s =>
    match s.toInt? with
    | some n => .ok n
    | none   => .error s!"Postgres decode error: invalid int4 '{s}'"
  | .int8, .text _ s =>
    match s.toInt? with
    | some n => .ok n
    | none   => .error s!"Postgres decode error: invalid int8 '{s}'"
  | .numeric,     .text _ s => .ok s
  | .text,        .text _ s => .ok s
  | .bool,        .text _ s =>
    match s with
    | "t" | "true"  | "TRUE"  | "1" => .ok true
    | "f" | "false" | "FALSE" | "0" => .ok false
    | other => .error s!"Postgres decode error: invalid bool '{other}'"
  | .timestamptz, .text _ s   => .ok s
  | .uuid,        .text _ s   => .ok s
  | .bytea,       .binary _ b => .ok b
  | .bytea,       .text _ s   => .ok s.toUTF8
  | .json,        .text _ s   => .ok s
  | .jsonb,       .text _ s   => .ok s
  | ty,           w           => .error s!"Postgres decode error: expected {ty.toSql}, got {repr w}"

def postgresSupports : SqlFeature → Bool
  | .anyValueAgg => false
  | _            => true

/-- Pure-Lean PostgreSQL dialect (`$1, $2` placeholders, OIDs, JSONB, RETURNING). -/
@[reducible] def Postgres : Dialect where
  name        := "PostgreSQL"
  Ty          := PgTy
  decEqTy     := inferInstance
  reprTy      := inferInstance
  Wire        := PgWire
  reprWire    := inferInstance
  toLean      := PgTy.toLean
  boolTy      := .bool
  intTy       := .int8
  textTy      := .text
  boolVal     := id
  intVal      := id
  textVal     := id
  typeSql     := PgTy.toSql
  placeholder := fun n => s!"${n}"
  nullWire    := .null 0
  isNullWire  := fun | .null _ => true | _ => false
  encode      := PgTy.encode
  decode      := PgTy.decode
  supports    := postgresSupports

/-! ### Operator Typeclass Instances for `Postgres` -/

instance {ty : PgTy} : SqlEq Postgres ty where

instance : SqlOrd Postgres .int4 where
instance : SqlOrd Postgres .int8 where
instance : SqlOrd Postgres .numeric where
instance : SqlOrd Postgres .text where
instance : SqlOrd Postgres .timestamptz where
instance : SqlOrd Postgres .uuid where

instance : SqlNumeric Postgres .int4 where
instance : SqlNumeric Postgres .int8 where
instance : SqlNumeric Postgres .numeric where

instance : SqlText Postgres .text where

instance : SqlJson Postgres .json where
instance : SqlJson Postgres .jsonb where

instance : SqlCast Postgres .int4 .int8 where
instance : SqlCast Postgres .int4 .numeric where
instance : SqlCast Postgres .int4 .text where
instance : SqlCast Postgres .int8 .numeric where
instance : SqlCast Postgres .int8 .text where
instance : SqlCast Postgres .text .uuid where
instance : SqlCast Postgres .text .json where
instance : SqlCast Postgres .text .jsonb where
instance : SqlCast Postgres .json .jsonb where
instance : SqlCast Postgres .jsonb .json where

instance : SqlIntLit Postgres .int4 where ofInt := id
instance : SqlIntLit Postgres .int8 where ofInt := id
instance : SqlBoolLit Postgres .bool where ofBool := id
instance : SqlTextLit Postgres .text where ofString := id

end Codd.Dialect
