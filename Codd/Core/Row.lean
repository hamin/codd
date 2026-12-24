import Codd.Core.Query

namespace Codd.Core

/-- Dependent product type for a decoded `Query` row. -/
@[reducible] def Row {d : Dialect} (scope : Scope d) : List (ColRef scope) → Type
  | []      => PUnit
  | r :: rs => r.ty.toType × Row scope rs

/-- Dependent product type for a decoded `ExprQuery` row. -/
@[reducible] def ExprRow {d : Dialect} (scope : Scope d) : List (SelectItem d scope) → Type
  | []      => PUnit
  | i :: is => i.ct.toType × ExprRow scope is

/-- Dependent product type for a decoded `GroupedQuery` row. -/
@[reducible] def AggRow {d : Dialect} (scope : Scope d) (keys : List (ColRef scope)) :
    List (AggItem d scope keys) → Type
  | []      => PUnit
  | i :: is => i.ct.toType × AggRow scope keys is

/-- Dependent product type for a decoded `RETURNING` row on a single table. -/
@[reducible] def TableRow {d : Dialect} (t : Table d) : List t.Col → Type
  | []      => PUnit
  | c :: cs => (t.colTy c).toType × TableRow t cs

def decodeRow {d : Dialect} (scope : Scope d) :
    (cols : List (ColRef scope)) → List d.Wire → Except String (Row scope cols)
  | [],      []      => .ok PUnit.unit
  | r :: rs, w :: ws => do
    let v ← r.ty.decodeVal w
    let rest ← decodeRow scope rs ws
    pure (v, rest)
  | _,       _       => .error "column count mismatch while decoding row"

def decodeExprRow {d : Dialect} (scope : Scope d) :
    (items : List (SelectItem d scope)) → List d.Wire → Except String (ExprRow scope items)
  | [],      []      => .ok PUnit.unit
  | i :: is, w :: ws => do
    let v ← i.ct.decodeVal w
    let rest ← decodeExprRow scope is ws
    pure (v, rest)
  | _,       _       => .error "column count mismatch while decoding expression row"

def decodeAggRow {d : Dialect} (scope : Scope d) (keys : List (ColRef scope)) :
    (items : List (AggItem d scope keys)) → List d.Wire → Except String (AggRow scope keys items)
  | [],      []      => .ok PUnit.unit
  | i :: is, w :: ws => do
    let v ← i.ct.decodeVal w
    let rest ← decodeAggRow scope keys is ws
    pure (v, rest)
  | _,       _       => .error "column count mismatch while decoding aggregate row"

def decodeTableRow {d : Dialect} (t : Table d) :
    (cols : List t.Col) → List d.Wire → Except String (TableRow t cols)
  | [],      []      => .ok PUnit.unit
  | c :: cs, w :: ws => do
    let v ← (t.colTy c).decodeVal w
    let rest ← decodeTableRow t cs ws
    pure (v, rest)
  | _,       _       => .error "column count mismatch while decoding table row"

end Codd.Core
