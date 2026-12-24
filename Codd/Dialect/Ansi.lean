import Codd.Core

namespace Codd.Dialect

open Codd.Core

inductive AnsiTy where
  | int
  | bigint
  | numeric
  | text
  | bool
  | timestamp
  | json
  deriving DecidableEq, Repr, BEq

inductive AnsiWire where
  | int   (v : Int)
  | float (v : Float)
  | text  (v : String)
  | bool  (v : Bool)
  | json  (v : String)
  | null
  deriving Repr, BEq

abbrev AnsiTy.toLean : AnsiTy → Type
  | .int       => Int
  | .bigint    => Int
  | .numeric   => Float
  | .text      => String
  | .bool      => Bool
  | .timestamp => String
  | .json      => String

def AnsiTy.toSql : AnsiTy → String
  | .int       => "INTEGER"
  | .bigint    => "BIGINT"
  | .numeric   => "NUMERIC"
  | .text      => "VARCHAR"
  | .bool      => "BOOLEAN"
  | .timestamp => "TIMESTAMP"
  | .json      => "JSON"

def AnsiTy.encode : (ty : AnsiTy) → ty.toLean → AnsiWire
  | .int,       v => .int v
  | .bigint,    v => .int v
  | .numeric,   v => .float v
  | .text,      v => .text v
  | .bool,      v => .bool v
  | .timestamp, v => .text v
  | .json,      v => .json v

def AnsiTy.decode : (ty : AnsiTy) → AnsiWire → Except String ty.toLean
  | .int,       .int v   => .ok v
  | .bigint,    .int v   => .ok v
  | .numeric,   .float v => .ok v
  | .text,      .text v  => .ok v
  | .bool,      .bool v  => .ok v
  | .timestamp, .text v  => .ok v
  | .json,      .json v  => .ok v
  | .json,      .text v  => .ok v
  | ty,         w        => .error s!"ANSI decode error: expected {ty.toSql}, got {repr w}"

/-- Pure ISO/IEC 9075 ANSI SQL dialect parameterized by standard edition (SQL:1999+). -/
@[reducible] def AnsiSql (std : SqlStandard) : Dialect where
  name        := s!"ANSI {std.label}"
  Ty          := AnsiTy
  decEqTy     := inferInstance
  reprTy      := inferInstance
  Wire        := AnsiWire
  reprWire    := inferInstance
  toLean      := AnsiTy.toLean
  boolTy      := .bool
  intTy       := .int
  textTy      := .text
  boolVal     := id
  intVal      := id
  textVal     := id
  typeSql     := AnsiTy.toSql
  placeholder := fun _ => "?"
  nullWire    := .null
  isNullWire  := fun | .null => true | _ => false
  encode      := AnsiTy.encode
  decode      := AnsiTy.decode
  supports    := std.supportsFeature

abbrev Ansi99   : Dialect := AnsiSql .sql99
abbrev Ansi2003 : Dialect := AnsiSql .sql2003
abbrev Ansi2008 : Dialect := AnsiSql .sql2008
abbrev Ansi2011 : Dialect := AnsiSql .sql2011
abbrev Ansi2016 : Dialect := AnsiSql .sql2016
abbrev Ansi2023 : Dialect := AnsiSql .sql2023

/-! ### Operator Typeclass Instances for `AnsiSql` -/

instance {std : SqlStandard} {ty : AnsiTy} : SqlEq (AnsiSql std) ty where

instance {std : SqlStandard} : SqlOrd (AnsiSql std) .int where
instance {std : SqlStandard} : SqlOrd (AnsiSql std) .bigint where
instance {std : SqlStandard} : SqlOrd (AnsiSql std) .numeric where
instance {std : SqlStandard} : SqlOrd (AnsiSql std) .text where
instance {std : SqlStandard} : SqlOrd (AnsiSql std) .timestamp where

instance {std : SqlStandard} : SqlNumeric (AnsiSql std) .int where
instance {std : SqlStandard} : SqlNumeric (AnsiSql std) .bigint where
instance {std : SqlStandard} : SqlNumeric (AnsiSql std) .numeric where

instance {std : SqlStandard} : SqlText (AnsiSql std) .text where
instance {std : SqlStandard} : SqlJson (AnsiSql std) .json where

instance {std : SqlStandard} : SqlCast (AnsiSql std) .int .bigint where
instance {std : SqlStandard} : SqlCast (AnsiSql std) .int .numeric where
instance {std : SqlStandard} : SqlCast (AnsiSql std) .int .text where
instance {std : SqlStandard} : SqlCast (AnsiSql std) .bigint .text where
instance {std : SqlStandard} : SqlCast (AnsiSql std) .text .json where

instance {std : SqlStandard} : SqlIntLit (AnsiSql std) .int where ofInt := id
instance {std : SqlStandard} : SqlIntLit (AnsiSql std) .bigint where ofInt := id
instance {std : SqlStandard} : SqlBoolLit (AnsiSql std) .bool where ofBool := id
instance {std : SqlStandard} : SqlTextLit (AnsiSql std) .text where ofString := id

end Codd.Dialect
