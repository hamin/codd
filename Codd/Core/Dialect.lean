import Codd.Core.Standard

namespace Codd.Core

/--
A `Dialect` parameterizes the entire SQL AST, type system, wire encoding,
placeholder style, identifier quoting, and ISO SQL feature capabilities.

Dialects are 100% pure Lean (zero `IO` or C FFI dependencies) so they can be
shared across SQL builders, C FFI drivers, and pure-Lean wire drivers alike.
-/
structure Dialect where
  name        : String
  Ty          : Type
  decEqTy     : DecidableEq Ty
  reprTy      : Repr Ty
  Wire        : Type
  reprWire    : Repr Wire
  toLean      : Ty → Type
  boolTy      : Ty
  intTy       : Ty
  textTy      : Ty
  boolVal     : Bool → toLean boolTy
  intVal      : Int → toLean intTy
  textVal     : String → toLean textTy
  typeSql     : Ty → String
  placeholder : Nat → String
  quoteIdent  : String → String := fun s => "\"" ++ s.replace "\"" "\"\"" ++ "\""
  nullWire    : Wire
  isNullWire  : Wire → Bool
  encode      : (ty : Ty) → toLean ty → Wire
  decode      : (ty : Ty) → Wire → Except String (toLean ty)
  supports    : SqlFeature → Bool

attribute [instance] Dialect.decEqTy
attribute [instance] Dialect.reprTy
attribute [instance] Dialect.reprWire

/-- Column type in a given `Dialect`, tracking explicit SQL `NULL`ability. -/
structure ColTy (d : Dialect) where
  base     : d.Ty
  nullable : Bool := false

instance {d : Dialect} : DecidableEq (ColTy d) := fun a b =>
  match d.decEqTy a.base b.base, decEq a.nullable b.nullable with
  | isTrue h1, isTrue h2 => isTrue (by cases a; cases b; simp_all)
  | isFalse h1, _ => isFalse (by intro h; cases h; exact h1 rfl)
  | _, isFalse h2 => isFalse (by intro h; cases h; exact h2 rfl)

instance {d : Dialect} : Repr (ColTy d) where
  reprPrec ct _ :=
    let b := d.reprTy.reprPrec ct.base 0
    if ct.nullable then s!"{b}?" else s!"{b}"

namespace ColTy

@[reducible] def toType {d : Dialect} : ColTy d → Type
  | ⟨b, false⟩ => d.toLean b
  | ⟨b, true⟩  => Option (d.toLean b)

@[reducible] def makeNullable {d : Dialect} (ct : ColTy d) : ColTy d :=
  { ct with nullable := true }

@[reducible] def nonNull {d : Dialect} (ty : d.Ty) : ColTy d :=
  { base := ty, nullable := false }

@[reducible] def opt {d : Dialect} (ty : d.Ty) : ColTy d :=
  { base := ty, nullable := true }

def encodeVal {d : Dialect} : (ct : ColTy d) → ct.toType → d.Wire
  | ⟨b, false⟩, v      => d.encode b v
  | ⟨b, true⟩,  some v => d.encode b v
  | ⟨_, true⟩,  none   => d.nullWire

def decodeVal {d : Dialect} : (ct : ColTy d) → d.Wire → Except String ct.toType
  | ⟨b, false⟩, w =>
    if d.isNullWire w then .error s!"unexpected NULL for non-nullable column of type {d.typeSql b}"
    else d.decode b w
  | ⟨b, true⟩, w =>
    if d.isNullWire w then .ok none
    else some <$> d.decode b w

end ColTy

/-! ### Dialect-Indexed Operator Typeclasses -/

/-- Types that support SQL equality (`=`, `<>`, `IN`, `IS DISTINCT FROM`). -/
class SqlEq (d : Dialect) (ty : d.Ty) : Prop

/-- Types that support SQL ordering (`<`, `<=`, `>`, `>=`, `BETWEEN`, `MIN`, `MAX`). -/
class SqlOrd (d : Dialect) (ty : d.Ty) : Prop

/-- Numeric types supporting arithmetic (`+`, `-`, `*`, `/`) and `SUM`/`AVG`. -/
class SqlNumeric (d : Dialect) (ty : d.Ty) : Prop

/-- Text types supporting `LIKE`, `ILIKE`, and string operations. -/
class SqlText (d : Dialect) (ty : d.Ty) : Prop

/-- JSON / JSONB types supporting SQL:2016 `JSON_VALUE`, `JSON_QUERY`, `JSON_EXISTS`. -/
class SqlJson (d : Dialect) (ty : d.Ty) : Prop

/-- Valid explicit `CAST(expr AS dst)` conversions within a dialect. -/
class SqlCast (d : Dialect) (src dst : d.Ty) : Prop

instance {d : Dialect} {ty : d.Ty} : SqlCast d ty ty where

/-- Types that accept Lean integer/nat literals directly in fluent expressions. -/
class SqlIntLit (d : Dialect) (ty : d.Ty) where
  ofInt : Int → d.toLean ty

/-- Types that accept Lean `Bool` literals directly in fluent expressions. -/
class SqlBoolLit (d : Dialect) (ty : d.Ty) where
  ofBool : Bool → d.toLean ty

/-- Types that accept Lean `String` literals directly in fluent expressions. -/
class SqlTextLit (d : Dialect) (ty : d.Ty) where
  ofString : String → d.toLean ty

end Codd.Core
