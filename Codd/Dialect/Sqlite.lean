import Codd.Core

namespace Codd.Dialect

open Codd.Core

/-- SQLite logical column types. -/
inductive SqliteTy where
  | integer
  | real
  | text
  | bool
  | blob
  | json
  deriving DecidableEq, Repr, BEq

namespace SqliteTy

abbrev toLean : SqliteTy → Type
  | .integer => Int
  | .real    => Float
  | .text    => String
  | .bool    => Bool
  | .blob    => ByteArray
  | .json    => String

def toSql : SqliteTy → String
  | .integer => "INTEGER"
  | .real    => "REAL"
  | .text    => "TEXT"
  | .bool    => "INTEGER"
  | .blob    => "BLOB"
  | .json    => "TEXT"

end SqliteTy

/-- Pure-Lean SQLite wire value representation. -/
inductive SqliteWire where
  | integer (v : Int)
  | real    (v : Float)
  | text    (v : String)
  | blob    (v : ByteArray)
  | null

instance : Repr SqliteWire where
  reprPrec
    | .integer v, _ => s!"SqliteWire.integer({v})"
    | .real v,    _ => s!"SqliteWire.real({v})"
    | .text v,    _ => s!"SqliteWire.text({repr v})"
    | .blob v,    _ => s!"SqliteWire.blob(<{v.size} bytes>)"
    | .null,      _ => "SqliteWire.null"

def SqliteTy.encode : (ty : SqliteTy) → ty.toLean → SqliteWire
  | .integer, v => .integer v
  | .real,    v => .real v
  | .text,    v => .text v
  | .bool,    v => .integer (if v then 1 else 0)
  | .blob,    v => .blob v
  | .json,    v => .text v

def SqliteTy.decode : (ty : SqliteTy) → SqliteWire → Except String ty.toLean
  | .integer, .integer v => .ok v
  | .real,    .real v    => .ok v
  | .real,    .integer v => .ok (Float.ofInt v)
  | .text,    .text v    => .ok v
  | .bool,    .integer v => .ok (v != 0)
  | .blob,    .blob v    => .ok v
  | .json,    .text v    => .ok v
  | ty,       w          => .error s!"SQLite decode error: expected {ty.toSql}, got {repr w}"

def sqliteSupports : SqlFeature → Bool
  | .joinedTable      => true
  | .outerJoin        => true
  | .fullOuterJoin    => true
  | .cte              => true
  | .recursiveCte     => true
  | .caseExpr         => true
  | .distinct         => true
  | .setOps           => true
  | .booleanType      => true
  | .groupByHaving    => true
  | .isDistinctFrom   => true
  | .windowFunctions  => true
  | .nullsOrdering    => true
  | .jsonValue        => true
  | .jsonQuery        => true
  | .jsonExists       => true
  | .jsonObject       => true
  | .jsonArray        => true
  | .returning        => true
  | .upsertOnConflict => true
  | .limitClause      => true
  | _                 => false

/-- Pure-Lean SQLite dialect (`?` placeholders, JSON1, RETURNING, window functions). -/
@[reducible] def Sqlite : Dialect where
  name        := "SQLite"
  Ty          := SqliteTy
  decEqTy     := inferInstance
  reprTy      := inferInstance
  Wire        := SqliteWire
  reprWire    := inferInstance
  toLean      := SqliteTy.toLean
  boolTy      := .bool
  intTy       := .integer
  textTy      := .text
  boolVal     := id
  intVal      := id
  textVal     := id
  typeSql     := SqliteTy.toSql
  placeholder := fun _ => "?"
  nullWire    := .null
  isNullWire  := fun | .null => true | _ => false
  encode      := SqliteTy.encode
  decode      := SqliteTy.decode
  supports    := sqliteSupports

/-! ### Operator Typeclass Instances for `Sqlite` -/

instance {ty : SqliteTy} : SqlEq Sqlite ty where

instance : SqlOrd Sqlite .integer where
instance : SqlOrd Sqlite .real where
instance : SqlOrd Sqlite .text where

instance : SqlNumeric Sqlite .integer where
instance : SqlNumeric Sqlite .real where

instance : SqlText Sqlite .text where
instance : SqlJson Sqlite .json where

instance : SqlCast Sqlite .integer .real where
instance : SqlCast Sqlite .integer .text where
instance : SqlCast Sqlite .real .text where
instance : SqlCast Sqlite .text .json where

instance : SqlIntLit Sqlite .integer where ofInt := id
instance : SqlBoolLit Sqlite .bool where ofBool := id
instance : SqlTextLit Sqlite .text where ofString := id

end Codd.Dialect
