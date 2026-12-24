import Codd.Sql.Render

namespace Codd.Sql

open Codd.Core

/-! ### Column & Scope Helpers -/

/-- Column expression for a single-table scope (`Users.col .id`). -/
@[reducible] def _root_.Codd.Core.Table.col {d : Dialect} (t : Table d) {alias : String} (c : t.Col) :
    Expr d [{ alias := alias, table := t, nullable := false }] (t.colTy c) :=
  .col (ColRef.ofSingle (alias := alias) c)

/-- Column expression for a single-table scope (inferred table). -/
@[reducible] def col {d : Dialect} {t : Table d} {alias : String} (c : t.Col) :
    Expr d [{ alias := alias, table := t, nullable := false }] (t.colTy c) :=
  .col (ColRef.ofSingle (alias := alias) c)

@[reducible] def applyNull {d : Dialect} (ct : ColTy d) : Bool → ColTy d
  | false => ct
  | true  => ct.makeNullable

private theorem colRef_ty_aux {d : Dialect} {e : ScopeEntry d} {a : String} {t : Table d} {n : Bool}
    (he : e = { alias := a, table := t, nullable := n }) (c : t.Col) :
    (match e.nullable with
     | false => e.table.colTy ((congrArg ScopeEntry.table he).symm ▸ c)
     | true  => (e.table.colTy ((congrArg ScopeEntry.table he).symm ▸ c)).makeNullable) =
    applyNull (t.colTy c) n := by
  cases he; cases n <;> rfl

private theorem applyNull_eq {d : Dialect} (ct : ColTy d) (n : Bool) :
    applyNull ct n = ⟨ct.base, ct.nullable || n⟩ := by
  cases ct; cases n <;> simp [applyNull, ColTy.makeNullable]

/-- Column expression for an aliased multi-table scope (`colOf "u" Users.id`). -/
def colOf {d : Dialect} {scope : Scope d} (alias : String) {t : Table d} {n : Bool}
    [h : HasAlias scope alias t n] (c : t.Col) :
    Expr d scope ⟨(t.colTy c).base, (t.colTy c).nullable || n⟩ :=
  (applyNull_eq (t.colTy c) n) ▸ (colRef_ty_aux h.eqEntry c) ▸ .col (@colRef d scope alias t n h c)

/-- Dot-notation column reference for aliased scopes (`Users.at "u" .id`). -/
def _root_.Codd.Core.Table.at {d : Dialect} {scope : Scope d} (t : Table d) (alias : String) (c : t.Col)
    {n : Bool} [h : HasAlias scope alias t n] :
    Expr d scope ⟨(t.colTy c).base, (t.colTy c).nullable || n⟩ :=
  colOf (h := h) alias c

/--
Typed scope handle passed into fluent closures (`.leftJoin`, `.where_`, `.orderBy`).
Carries `scope` in its type so multi-table joins never need manual `abbrev` scope
declarations, and coerces to `(c : t.Col) → Expr ...` on single-table queries so
you can write `fun u => u .id .> 10`.
-/
structure ScopeRef (d : Dialect) (scope : Scope d) where
  mk ::

namespace ScopeRef

def col {d : Dialect} {scope : Scope d} (_ : ScopeRef d scope)
    (alias : String) (t : Table d) (c : t.Col)
    {n : Bool} [h : HasAlias scope alias t n] :
    Expr d scope ⟨(t.colTy c).base, (t.colTy c).nullable || n⟩ :=
  t.at (scope := scope) (h := h) alias c

def ref {d : Dialect} {scope : Scope d} (_ : ScopeRef d scope)
    (alias : String) (t : Table d) (c : t.Col)
    {n : Bool} [h : HasAlias scope alias t n] : ColRef scope :=
  @colRef d scope alias t n h c

instance {d : Dialect} {t : Table d} {alias : String} :
    CoeFun (ScopeRef d [{ alias := alias, table := t, nullable := false }])
      (fun _ => (c : t.Col) → Expr d [{ alias := alias, table := t, nullable := false }] (t.colTy c)) where
  coe _ c := t.col (alias := alias) c

end ScopeRef

/-! ### Literals & Direct Coercions (`10`, `true`, `"A%"`) -/

def lit {d : Dialect} {scope : Scope d} (ty : d.Ty) (v : d.toLean ty) :
    Expr d scope ⟨ty, false⟩ :=
  .lit ⟨ty, false⟩ v

def litInt {d : Dialect} {scope : Scope d} (n : Int) :
    Expr d scope ⟨d.intTy, false⟩ :=
  .lit ⟨d.intTy, false⟩ (d.intVal n)

def litText {d : Dialect} {scope : Scope d} (s : String) :
    Expr d scope ⟨d.textTy, false⟩ :=
  .lit ⟨d.textTy, false⟩ (d.textVal s)

def litBool {d : Dialect} {scope : Scope d} (b : Bool) :
    Expr d scope ⟨d.boolTy, false⟩ :=
  .lit ⟨d.boolTy, false⟩ (d.boolVal b)

instance {d : Dialect} {scope : Scope d} {ty : d.Ty} [SqlIntLit d ty] {n : Nat} :
    OfNat (Expr d scope ⟨ty, false⟩) n where
  ofNat := .lit ⟨ty, false⟩ (SqlIntLit.ofInt (Int.ofNat n))

instance {d : Dialect} {scope : Scope d} {ty : d.Ty} [SqlIntLit d ty] :
    Coe Int (Expr d scope ⟨ty, false⟩) where
  coe v := .lit ⟨ty, false⟩ (SqlIntLit.ofInt v)

instance {d : Dialect} {scope : Scope d} {ty : d.Ty} [SqlTextLit d ty] :
    Coe String (Expr d scope ⟨ty, false⟩) where
  coe s := .lit ⟨ty, false⟩ (SqlTextLit.ofString s)

instance {d : Dialect} {scope : Scope d} {ty : d.Ty} [SqlBoolLit d ty] :
    Coe Bool (Expr d scope ⟨ty, false⟩) where
  coe b := .lit ⟨ty, false⟩ (SqlBoolLit.ofBool b)

@[reducible] def aggLitInt {d : Dialect} {scope : Scope d} {keys : List (ColRef scope)}
    (n : Int) : AggExpr d scope keys ⟨d.intTy, false⟩ :=
  .lit ⟨d.intTy, false⟩ (d.intVal n)

instance {d : Dialect} {scope : Scope d} {keys : List (ColRef scope)} {ty : d.Ty} [SqlIntLit d ty] {n : Nat} :
    OfNat (AggExpr d scope keys ⟨ty, false⟩) n where
  ofNat := .lit ⟨ty, false⟩ (SqlIntLit.ofInt (Int.ofNat n))

instance {d : Dialect} {scope : Scope d} {keys : List (ColRef scope)} {ty : d.Ty} [SqlIntLit d ty] :
    Coe Int (AggExpr d scope keys ⟨ty, false⟩) where
  coe v := .lit ⟨ty, false⟩ (SqlIntLit.ofInt v)

/-! ### Ordering, Projection & Aggregate Helpers -/

def asc {d : Dialect} {scope : Scope d} {ct : ColTy d}
    (e : Expr d scope ct) (nulls : NullsOrder := .default) : OrderItem d scope :=
  { ct, expr := e, dir := .asc, nulls }

def desc {d : Dialect} {scope : Scope d} {ct : ColTy d}
    (e : Expr d scope ct) (nulls : NullsOrder := .default) : OrderItem d scope :=
  { ct, expr := e, dir := .desc, nulls }

@[reducible] def selectExpr {d : Dialect} {scope : Scope d} {ct : ColTy d}
    (e : Expr d scope ct) (alias : Option String := none) : SelectItem d scope :=
  { ct, item := .expr e, alias }

@[reducible] def selectWin {d : Dialect} {scope : Scope d} {ct : ColTy d}
    (w : WindowExpr d scope ct) (alias : Option String := none) : SelectItem d scope :=
  { ct, item := .window w, alias }

@[reducible] def aggKey {d : Dialect} {scope : Scope d} {keys : List (ColRef scope)}
    (r : ColRef scope) (inKeys : r ∈ keys := by codd_in_keys)
    (alias : Option String := none) : AggItem d scope keys :=
  { ct := r.ty, expr := .key r inKeys, alias }

@[reducible] def aggCountAll {d : Dialect} {scope : Scope d} {keys : List (ColRef scope)}
    (alias : Option String := none) : AggItem d scope keys :=
  { ct := ⟨d.intTy, false⟩, expr := .countAll, alias }

@[reducible] def aggSum {d : Dialect} {scope : Scope d} {keys : List (ColRef scope)}
    {b : d.Ty} {n : Bool} [SqlNumeric d b]
    (e : Expr d scope ⟨b, n⟩) (alias : Option String := none) : AggItem d scope keys :=
  { ct := ⟨b, true⟩, expr := .sum e, alias }

@[reducible] def aggAvg {d : Dialect} {scope : Scope d} {keys : List (ColRef scope)}
    {b : d.Ty} {n : Bool} [SqlNumeric d b]
    (e : Expr d scope ⟨b, n⟩) (alias : Option String := none) : AggItem d scope keys :=
  { ct := ⟨b, true⟩, expr := .avg e, alias }

@[reducible] def aggMin {d : Dialect} {scope : Scope d} {keys : List (ColRef scope)}
    {b : d.Ty} {n : Bool} [SqlOrd d b]
    (e : Expr d scope ⟨b, n⟩) (alias : Option String := none) : AggItem d scope keys :=
  { ct := ⟨b, true⟩, expr := .min e, alias }

@[reducible] def aggMax {d : Dialect} {scope : Scope d} {keys : List (ColRef scope)}
    {b : d.Ty} {n : Bool} [SqlOrd d b]
    (e : Expr d scope ⟨b, n⟩) (alias : Option String := none) : AggItem d scope keys :=
  { ct := ⟨b, true⟩, expr := .max e, alias }

/-! ### `AsExpr`: Seamless Column-or-Literal Operands (Even Against Nullable Columns) -/

class AsExpr (d : Dialect) (scope : Scope d) (b : d.Ty) (α : Type) (n : outParam Bool) where
  toExpr : α → Expr d scope ⟨b, n⟩

instance (priority := high) {d : Dialect} {scope : Scope d} {b : d.Ty} {n : Bool} :
    AsExpr d scope b (Expr d scope ⟨b, n⟩) n where
  toExpr := id

instance {d : Dialect} {scope : Scope d} {b : d.Ty} [SqlIntLit d b] :
    AsExpr d scope b Nat false where
  toExpr v := .lit ⟨b, false⟩ (SqlIntLit.ofInt (Int.ofNat v))

instance {d : Dialect} {scope : Scope d} {b : d.Ty} [SqlIntLit d b] :
    AsExpr d scope b Int false where
  toExpr v := .lit ⟨b, false⟩ (SqlIntLit.ofInt v)

instance {d : Dialect} {scope : Scope d} {b : d.Ty} [SqlTextLit d b] :
    AsExpr d scope b String false where
  toExpr s := .lit ⟨b, false⟩ (SqlTextLit.ofString s)

instance {d : Dialect} {scope : Scope d} {b : d.Ty} [SqlBoolLit d b] :
    AsExpr d scope b Bool false where
  toExpr v := .lit ⟨b, false⟩ (SqlBoolLit.ofBool v)

/-! ### Drizzle-Style Prefix Combinators -/

def eq {d : Dialect} {scope : Scope d} {b : d.Ty} {n1 n2 : Bool} {β : Type}
    (a : Expr d scope ⟨b, n1⟩) (c : β) [AsExpr d scope b β n2] [SqlEq d b] :
    Expr d scope ⟨d.boolTy, n1 || n2⟩ := .eq a (AsExpr.toExpr c)

def neq {d : Dialect} {scope : Scope d} {b : d.Ty} {n1 n2 : Bool} {β : Type}
    (a : Expr d scope ⟨b, n1⟩) (c : β) [AsExpr d scope b β n2] [SqlEq d b] :
    Expr d scope ⟨d.boolTy, n1 || n2⟩ := .neq a (AsExpr.toExpr c)

def lt {d : Dialect} {scope : Scope d} {b : d.Ty} {n1 n2 : Bool} {β : Type}
    (a : Expr d scope ⟨b, n1⟩) (c : β) [AsExpr d scope b β n2] [SqlOrd d b] :
    Expr d scope ⟨d.boolTy, n1 || n2⟩ := .lt a (AsExpr.toExpr c)

def le {d : Dialect} {scope : Scope d} {b : d.Ty} {n1 n2 : Bool} {β : Type}
    (a : Expr d scope ⟨b, n1⟩) (c : β) [AsExpr d scope b β n2] [SqlOrd d b] :
    Expr d scope ⟨d.boolTy, n1 || n2⟩ := .le a (AsExpr.toExpr c)

def gt {d : Dialect} {scope : Scope d} {b : d.Ty} {n1 n2 : Bool} {β : Type}
    (a : Expr d scope ⟨b, n1⟩) (c : β) [AsExpr d scope b β n2] [SqlOrd d b] :
    Expr d scope ⟨d.boolTy, n1 || n2⟩ := .gt a (AsExpr.toExpr c)

def ge {d : Dialect} {scope : Scope d} {b : d.Ty} {n1 n2 : Bool} {β : Type}
    (a : Expr d scope ⟨b, n1⟩) (c : β) [AsExpr d scope b β n2] [SqlOrd d b] :
    Expr d scope ⟨d.boolTy, n1 || n2⟩ := .ge a (AsExpr.toExpr c)

def add_ {d : Dialect} {scope : Scope d} {b : d.Ty} {n1 n2 : Bool} {β : Type}
    (a : Expr d scope ⟨b, n1⟩) (c : β) [AsExpr d scope b β n2] [SqlNumeric d b] :
    Expr d scope ⟨b, n1 || n2⟩ := .add a (AsExpr.toExpr c)

def sub_ {d : Dialect} {scope : Scope d} {b : d.Ty} {n1 n2 : Bool} {β : Type}
    (a : Expr d scope ⟨b, n1⟩) (c : β) [AsExpr d scope b β n2] [SqlNumeric d b] :
    Expr d scope ⟨b, n1 || n2⟩ := .sub a (AsExpr.toExpr c)

def mul_ {d : Dialect} {scope : Scope d} {b : d.Ty} {n1 n2 : Bool} {β : Type}
    (a : Expr d scope ⟨b, n1⟩) (c : β) [AsExpr d scope b β n2] [SqlNumeric d b] :
    Expr d scope ⟨b, n1 || n2⟩ := .mul a (AsExpr.toExpr c)

def div_ {d : Dialect} {scope : Scope d} {b : d.Ty} {n1 n2 : Bool} {β : Type}
    (a : Expr d scope ⟨b, n1⟩) (c : β) [AsExpr d scope b β n2] [SqlNumeric d b] :
    Expr d scope ⟨b, n1 || n2⟩ := .div a (AsExpr.toExpr c)

def isDistinctFrom {d : Dialect} {scope : Scope d} {b : d.Ty} {n1 n2 : Bool} {β : Type}
    (a : Expr d scope ⟨b, n1⟩) (c : β) [AsExpr d scope b β n2] [SqlEq d b]
    (ok : d.supports .isDistinctFrom = true := by codd_feature) :
    Expr d scope ⟨d.boolTy, false⟩ := .isDistinctFrom ok a (AsExpr.toExpr c)

def and_ {d : Dialect} {scope : Scope d}
    (a b : Expr d scope ⟨d.boolTy, false⟩) : Expr d scope ⟨d.boolTy, false⟩ := .and a b

def or_ {d : Dialect} {scope : Scope d}
    (a b : Expr d scope ⟨d.boolTy, false⟩) : Expr d scope ⟨d.boolTy, false⟩ := .or a b

def not_ {d : Dialect} {scope : Scope d}
    (a : Expr d scope ⟨d.boolTy, false⟩) : Expr d scope ⟨d.boolTy, false⟩ := .not a

/-! ### Chained Methods on `Expr` (`.orFalse`, `.descNullsLast`, `.jsonValue`, ...) -/

end Codd.Sql

namespace Codd.Core

def Expr.orFalse {d : Dialect} {scope : Scope d}
    (e : Expr d scope ⟨d.boolTy, true⟩) : Expr d scope ⟨d.boolTy, false⟩ :=
  .coalesce e (Codd.Sql.litBool false)

def Expr.orTrue {d : Dialect} {scope : Scope d}
    (e : Expr d scope ⟨d.boolTy, true⟩) : Expr d scope ⟨d.boolTy, false⟩ :=
  .coalesce e (Codd.Sql.litBool true)

def Expr.asc {d : Dialect} {scope : Scope d} {ct : ColTy d}
    (e : Expr d scope ct) : OrderItem d scope :=
  { ct, expr := e, dir := .asc, nulls := .default }

def Expr.desc {d : Dialect} {scope : Scope d} {ct : ColTy d}
    (e : Expr d scope ct) : OrderItem d scope :=
  { ct, expr := e, dir := .desc, nulls := .default }

def Expr.ascNullsFirst {d : Dialect} {scope : Scope d} {ct : ColTy d}
    (e : Expr d scope ct) : OrderItem d scope :=
  { ct, expr := e, dir := .asc, nulls := .nullsFirst }

def Expr.descNullsLast {d : Dialect} {scope : Scope d} {ct : ColTy d}
    (e : Expr d scope ct) : OrderItem d scope :=
  { ct, expr := e, dir := .desc, nulls := .nullsLast }

/-! ### Fluent `FROM`, `JOIN`, `SELECT`, `WHERE`, `GROUP BY`, `ORDER BY`, `LIMIT` -/

/-- Start a query from a table (alias defaults to `t.name`). -/
def Table.query {d : Dialect} (t : Table d) (alias : String := t.name) :
    From d [{ alias := alias, table := t, nullable := false }] :=
  .base t alias

def From.innerJoin {d : Dialect} {s1 : Scope d} (lhs : From d s1)
    (t : Table d) (alias : String := t.name)
    (onCond : Codd.Sql.ScopeRef d (Scope.merge .inner s1 [{ alias := alias, table := t, nullable := false }]) →
      Expr d (Scope.merge .inner s1 [{ alias := alias, table := t, nullable := false }]) ⟨d.boolTy, false⟩)
    (disjoint : Scope.DisjointAliases s1 [{ alias := alias, table := t, nullable := false }] := by codd_disjoint_aliases)
    (capOk : d.supports .joinedTable = true := by codd_feature) :
    From d (Scope.merge .inner s1 [{ alias := alias, table := t, nullable := false }]) :=
  .join .inner lhs (.base t alias) (onCond ⟨⟩) disjoint capOk

def From.leftJoin {d : Dialect} {s1 : Scope d} (lhs : From d s1)
    (t : Table d) (alias : String := t.name)
    (onCond : Codd.Sql.ScopeRef d (Scope.merge .left s1 [{ alias := alias, table := t, nullable := false }]) →
      Expr d (Scope.merge .left s1 [{ alias := alias, table := t, nullable := false }]) ⟨d.boolTy, false⟩)
    (disjoint : Scope.DisjointAliases s1 [{ alias := alias, table := t, nullable := false }] := by codd_disjoint_aliases)
    (capOk : d.supports .joinedTable = true := by codd_feature) :
    From d (Scope.merge .left s1 [{ alias := alias, table := t, nullable := false }]) :=
  .join .left lhs (.base t alias) (onCond ⟨⟩) disjoint capOk

def From.rightJoin {d : Dialect} {s1 : Scope d} (lhs : From d s1)
    (t : Table d) (alias : String := t.name)
    (onCond : Codd.Sql.ScopeRef d (Scope.merge .right s1 [{ alias := alias, table := t, nullable := false }]) →
      Expr d (Scope.merge .right s1 [{ alias := alias, table := t, nullable := false }]) ⟨d.boolTy, false⟩)
    (disjoint : Scope.DisjointAliases s1 [{ alias := alias, table := t, nullable := false }] := by codd_disjoint_aliases)
    (capOk : d.supports .joinedTable = true := by codd_feature) :
    From d (Scope.merge .right s1 [{ alias := alias, table := t, nullable := false }]) :=
  .join .right lhs (.base t alias) (onCond ⟨⟩) disjoint capOk

def From.fullJoin {d : Dialect} {s1 : Scope d} (lhs : From d s1)
    (t : Table d) (alias : String := t.name)
    (onCond : Codd.Sql.ScopeRef d (Scope.merge .full s1 [{ alias := alias, table := t, nullable := false }]) →
      Expr d (Scope.merge .full s1 [{ alias := alias, table := t, nullable := false }]) ⟨d.boolTy, false⟩)
    (disjoint : Scope.DisjointAliases s1 [{ alias := alias, table := t, nullable := false }] := by codd_disjoint_aliases)
    (capOk : d.supports .fullOuterJoin = true := by codd_feature) :
    From d (Scope.merge .full s1 [{ alias := alias, table := t, nullable := false }]) :=
  .join .full lhs (.base t alias) (onCond ⟨⟩) disjoint capOk

def From.select {d : Dialect} {scope : Scope d} (f : From d scope)
    (cols : List (ColRef scope))
    (nonEmpty : cols ≠ [] := by codd_nonempty)
    (distinctCols : cols.Nodup := by codd_nodup) : Query d scope cols :=
  { fromTree := f, nonEmpty, distinctCols }

def From.selectCols {d : Dialect} {t : Table d} {alias : String}
    (f : From d [{ alias := alias, table := t, nullable := false }])
    (cols : List t.Col)
    (nonEmpty : (cols.map (ColRef.ofSingle (alias := alias))) ≠ [] := by codd_nonempty)
    (distinctCols : (cols.map (ColRef.ofSingle (alias := alias))).Nodup := by codd_nodup) :
    Query d [{ alias := alias, table := t, nullable := false }]
      (cols.map (ColRef.ofSingle (alias := alias))) :=
  { fromTree := f, nonEmpty, distinctCols }

def From.selectExprs {d : Dialect} {scope : Scope d} (f : From d scope)
    (items : List (SelectItem d scope))
    (nonEmptyItems : items.length > 0 := by codd_nonempty) :
    ExprQuery d scope items :=
  { fromTree := f, nonEmptyItems }

/-! ### `Query` Combinators (100% SQL Vocabulary) -/

def Query.distinct {d : Dialect} {scope : Scope d} {cols : List (ColRef scope)}
    (q : Query d scope cols) : Query d scope cols :=
  { q with isDistinct := true }

def Query.whereExpr {d : Dialect} {scope : Scope d} {cols : List (ColRef scope)}
    (q : Query d scope cols) (cond : Expr d scope ⟨d.boolTy, false⟩) : Query d scope cols :=
  { q with whereClause := some cond }

def Query.where_ {d : Dialect} {scope : Scope d} {cols : List (ColRef scope)}
    (q : Query d scope cols)
    (cond : Codd.Sql.ScopeRef d scope → Expr d scope ⟨d.boolTy, false⟩) : Query d scope cols :=
  { q with whereClause := some (cond ⟨⟩) }

def Query.andWhere {d : Dialect} {scope : Scope d} {cols : List (ColRef scope)}
    (q : Query d scope cols)
    (extra : Codd.Sql.ScopeRef d scope → Expr d scope ⟨d.boolTy, false⟩) : Query d scope cols :=
  match q.whereClause with
  | none   => { q with whereClause := some (extra ⟨⟩) }
  | some w => { q with whereClause := some (.and w (extra ⟨⟩)) }

def Query.orWhere {d : Dialect} {scope : Scope d} {cols : List (ColRef scope)}
    (q : Query d scope cols)
    (extra : Codd.Sql.ScopeRef d scope → Expr d scope ⟨d.boolTy, false⟩) : Query d scope cols :=
  match q.whereClause with
  | none   => { q with whereClause := some (extra ⟨⟩) }
  | some w => { q with whereClause := some (.or w (extra ⟨⟩)) }

def Query.orderBy {d : Dialect} {scope : Scope d} {cols : List (ColRef scope)}
    (q : Query d scope cols)
    (items : Codd.Sql.ScopeRef d scope → List (OrderItem d scope)) : Query d scope cols :=
  { q with orderByClause := q.orderByClause ++ items ⟨⟩ }

def Query.limit {d : Dialect} {scope : Scope d} {cols : List (ColRef scope)}
    (q : Query d scope cols) (n : Nat) : Query d scope cols :=
  { q with limitClause := some n }

def Query.offset {d : Dialect} {scope : Scope d} {cols : List (ColRef scope)}
    (q : Query d scope cols) (n : Nat) : Query d scope cols :=
  { q with offsetClause := some n }

def Query.union {d : Dialect}
    {s1 s2 : Scope d} {c1 : List (ColRef s1)} {c2 : List (ColRef s2)}
    (lhs : Query d s1 c1) (rhs : Query d s2 c2)
    (sameTypes : c1.map ColRef.ty = c2.map ColRef.ty := by decide)
    (capOk : d.supports .setOps = true := by codd_feature) :
    SetOpQuery d (s1 := s1) (s2 := s2) (c1 := c1) (c2 := c2) :=
  { op := .union, lhs, rhs, sameTypes, capOk }

def Query.unionAll {d : Dialect}
    {s1 s2 : Scope d} {c1 : List (ColRef s1)} {c2 : List (ColRef s2)}
    (lhs : Query d s1 c1) (rhs : Query d s2 c2)
    (sameTypes : c1.map ColRef.ty = c2.map ColRef.ty := by decide)
    (capOk : d.supports .setOps = true := by codd_feature) :
    SetOpQuery d (s1 := s1) (s2 := s2) (c1 := c1) (c2 := c2) :=
  { op := .unionAll, lhs, rhs, sameTypes, capOk }

/-! ### `ExprQuery` Combinators -/

def ExprQuery.distinct {d : Dialect} {scope : Scope d} {items : List (SelectItem d scope)}
    (q : ExprQuery d scope items) : ExprQuery d scope items :=
  { q with isDistinct := true }

def ExprQuery.whereExpr {d : Dialect} {scope : Scope d} {items : List (SelectItem d scope)}
    (q : ExprQuery d scope items) (cond : Expr d scope ⟨d.boolTy, false⟩) :
    ExprQuery d scope items :=
  { q with whereClause := some cond }

def ExprQuery.where_ {d : Dialect} {scope : Scope d} {items : List (SelectItem d scope)}
    (q : ExprQuery d scope items)
    (cond : Codd.Sql.ScopeRef d scope → Expr d scope ⟨d.boolTy, false⟩) :
    ExprQuery d scope items :=
  { q with whereClause := some (cond ⟨⟩) }

def ExprQuery.orderBy {d : Dialect} {scope : Scope d} {items : List (SelectItem d scope)}
    (q : ExprQuery d scope items)
    (ord : Codd.Sql.ScopeRef d scope → List (OrderItem d scope)) :
    ExprQuery d scope items :=
  { q with orderByClause := q.orderByClause ++ ord ⟨⟩ }

def ExprQuery.limit {d : Dialect} {scope : Scope d} {items : List (SelectItem d scope)}
    (q : ExprQuery d scope items) (n : Nat) :
    ExprQuery d scope items :=
  { q with limitClause := some n }

def ExprQuery.offset {d : Dialect} {scope : Scope d} {items : List (SelectItem d scope)}
    (q : ExprQuery d scope items) (n : Nat) :
    ExprQuery d scope items :=
  { q with offsetClause := some n }

/-! ### `GROUP BY` / `HAVING` Builders -/

structure GroupedFrom (d : Dialect) (scope : Scope d) (keys : List (ColRef scope)) where
  fromTree     : From d scope
  nonEmptyKeys : keys ≠ [] := by codd_nonempty

def From.groupBy {d : Dialect} {scope : Scope d} (f : From d scope)
    (keys : List (ColRef scope))
    (nonEmptyKeys : keys ≠ [] := by codd_nonempty) : GroupedFrom d scope keys :=
  { fromTree := f, nonEmptyKeys }

def From.groupByCols {d : Dialect} {t : Table d} {alias : String}
    (f : From d [{ alias := alias, table := t, nullable := false }])
    (keys : List t.Col)
    (nonEmptyKeys : (keys.map (ColRef.ofSingle (alias := alias))) ≠ [] := by codd_nonempty) :
    GroupedFrom d [{ alias := alias, table := t, nullable := false }]
      (keys.map (ColRef.ofSingle (alias := alias))) :=
  { fromTree := f, nonEmptyKeys }

def GroupedFrom.select {d : Dialect} {scope : Scope d} {keys : List (ColRef scope)}
    (g : GroupedFrom d scope keys) (items : List (AggItem d scope keys))
    (nonEmptyItems : items.length > 0 := by codd_nonempty) :
    GroupedQuery d scope keys items :=
  { fromTree := g.fromTree, nonEmptyKeys := g.nonEmptyKeys, nonEmptyItems }

def GroupedQuery.where_ {d : Dialect} {scope : Scope d}
    {keys : List (ColRef scope)} {items : List (AggItem d scope keys)}
    (q : GroupedQuery d scope keys items)
    (cond : Codd.Sql.ScopeRef d scope → Expr d scope ⟨d.boolTy, false⟩) :
    GroupedQuery d scope keys items :=
  { q with whereClause := some (cond ⟨⟩) }

def GroupedQuery.having {d : Dialect} {scope : Scope d}
    {keys : List (ColRef scope)} {items : List (AggItem d scope keys)}
    (q : GroupedQuery d scope keys items) (cond : AggExpr d scope keys ⟨d.boolTy, false⟩) :
    GroupedQuery d scope keys items :=
  { q with havingClause := some cond }

def GroupedQuery.orderBy {d : Dialect} {scope : Scope d}
    {keys : List (ColRef scope)} {items : List (AggItem d scope keys)}
    (q : GroupedQuery d scope keys items)
    (ord : Codd.Sql.ScopeRef d scope → List (OrderItem d scope)) :
    GroupedQuery d scope keys items :=
  { q with orderByClause := q.orderByClause ++ ord ⟨⟩ }

def GroupedQuery.limit {d : Dialect} {scope : Scope d}
    {keys : List (ColRef scope)} {items : List (AggItem d scope keys)}
    (q : GroupedQuery d scope keys items) (n : Nat) :
    GroupedQuery d scope keys items :=
  { q with limitClause := some n }

def GroupedQuery.offset {d : Dialect} {scope : Scope d}
    {keys : List (ColRef scope)} {items : List (AggItem d scope keys)}
    (q : GroupedQuery d scope keys items) (n : Nat) :
    GroupedQuery d scope keys items :=
  { q with offsetClause := some n }

end Codd.Core

namespace Codd.Sql

open _root_.Codd.Core

/-- Start a query from a single table (default alias = table name). -/
def from_ {d : Dialect} (t : Table d) (alias : String := t.name) :
    From d [{ alias := alias, table := t, nullable := false }] :=
  .base t alias

/-- Start a query from a table with an explicit alias. -/
def fromAs {d : Dialect} (t : Table d) (alias : String) :
    From d [{ alias := alias, table := t, nullable := false }] :=
  .base t alias

/-! ### Opt-In Infix Operators (`open scoped Codd.Sql`) -/

scoped infixl:65 " .+ "  => Codd.Sql.add_
scoped infixl:65 " .- "  => Codd.Sql.sub_
scoped infixl:70 " .* "  => Codd.Sql.mul_
scoped infixl:70 " ./ "  => Codd.Sql.div_

scoped infix:50  " .== " => Codd.Sql.eq
scoped infix:50  " .!= " => Codd.Sql.neq
scoped infix:50  " .< "  => Codd.Sql.lt
scoped infix:50  " .<= " => Codd.Sql.le
scoped infix:50  " .> "  => Codd.Sql.gt
scoped infix:50  " .>= " => Codd.Sql.ge

scoped infixr:35 " .&& " => Codd.Core.Expr.and
scoped infixr:30 " .|| " => Codd.Core.Expr.or
scoped prefix:40 ".! "   => Codd.Core.Expr.not

/-! ### DML Builders -/

@[reducible] def assign {d : Dialect} {t : Table d} (c : t.Col) (v : (t.colTy c).toType) : ColAssign d t :=
  { col := c, val := v }

def insertInto {d : Dialect} (t : Table d)
    (assignments : List (ColAssign d t))
    (returningCols : List t.Col := [])
    (nonEmpty : assignments.length > 0 := by codd_nonempty)
    (distinct : (assignments.map ColAssign.col).Nodup := by codd_nodup)
    (allRequired : t.requiredInsertCols.all (fun c => (assignments.map ColAssign.col).contains c) = true := by codd_insert_required)
    (returningOk : (returningCols.isEmpty || d.supports .returning) = true := by codd_feature) :
    InsertQuery d t returningCols :=
  { assignments, nonEmpty, distinct, allRequired, returningOk }

def updateTable {d : Dialect} (t : Table d)
    (assignments : List (ColAssign d t))
    (whereClause : Option (Expr d (Scope.single t) ⟨d.boolTy, false⟩) := none)
    (returningCols : List t.Col := [])
    (nonEmpty : assignments.length > 0 := by codd_nonempty)
    (distinct : (assignments.map ColAssign.col).Nodup := by codd_nodup)
    (returningOk : (returningCols.isEmpty || d.supports .returning) = true := by codd_feature) :
    UpdateQuery d t returningCols :=
  { assignments, nonEmpty, distinct, whereClause, returningOk }

def deleteFrom {d : Dialect} (t : Table d)
    (whereClause : Option (Expr d (Scope.single t) ⟨d.boolTy, false⟩) := none)
    (returningCols : List t.Col := [])
    (returningOk : (returningCols.isEmpty || d.supports .returning) = true := by codd_feature) :
    DeleteQuery d t returningCols :=
  { whereClause, returningOk }

end Codd.Sql
