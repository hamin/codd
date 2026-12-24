import Codd.Core.Expr

namespace Codd.Core

/-! ### Aliased `FROM` Trees -/

/--
A statically typed `FROM` clause tree with explicit table aliases,
typed `ON` predicates, disjoint-alias enforcement, and dialect capability gating.
-/
inductive From (d : Dialect) : Scope d → Type 1 where
  | base : (t : Table d) → (alias : String := t.name) →
      From d [{ alias := alias, table := t, nullable := false }]
  | join : {s1 s2 : Scope d} →
      (kind : JoinKind) →
      (lhs : From d s1) →
      (rhs : From d s2) →
      (onCond : Expr d (Scope.merge kind s1 s2) ⟨d.boolTy, false⟩) →
      (disjoint : Scope.DisjointAliases s1 s2 := by codd_disjoint_aliases) →
      (capOk : (if kind == .full then d.supports .fullOuterJoin else d.supports .joinedTable) = true := by codd_feature) →
      From d (Scope.merge kind s1 s2)

/-! ### SELECT Queries -/

/-- A column-projected `SELECT` query enforcing non-empty, duplicate-free projections. -/
structure Query (d : Dialect) (scope : Scope d) (cols : List (ColRef scope)) where
  fromTree      : From d scope
  isDistinct    : Bool := false
  nonEmpty      : cols ≠ [] := by codd_nonempty
  distinctCols  : cols.Nodup := by codd_nodup
  whereClause   : Option (Expr d scope ⟨d.boolTy, false⟩) := none
  orderByClause : List (OrderItem d scope) := []
  limitClause   : Option Nat := none
  offsetClause  : Option Nat := none

/-- A general expression/window `SELECT` query (supports computed columns, JSON, window functions). -/
structure ExprQuery (d : Dialect) (scope : Scope d) (items : List (SelectItem d scope)) where
  fromTree      : From d scope
  isDistinct    : Bool := false
  nonEmptyItems : items.length > 0 := by codd_nonempty
  whereClause   : Option (Expr d scope ⟨d.boolTy, false⟩) := none
  orderByClause : List (OrderItem d scope) := []
  limitClause   : Option Nat := none
  offsetClause  : Option Nat := none

/-- A `GROUP BY` / `HAVING` query enforcing key membership for all bare columns. -/
structure GroupedQuery (d : Dialect) (scope : Scope d)
    (keys : List (ColRef scope)) (items : List (AggItem d scope keys)) where
  fromTree      : From d scope
  whereClause   : Option (Expr d scope ⟨d.boolTy, false⟩) := none
  nonEmptyKeys  : keys ≠ [] := by codd_nonempty
  nonEmptyItems : items.length > 0 := by codd_nonempty
  havingClause  : Option (AggExpr d scope keys ⟨d.boolTy, false⟩) := none
  orderByClause : List (OrderItem d scope) := []
  limitClause   : Option Nat := none
  offsetClause  : Option Nat := none

/-! ### Set Operations (SQL:1999 `F302`/`F304`) -/

inductive SetOpKind where
  | union
  | unionAll
  | intersect
  | except
  deriving DecidableEq, Repr, BEq

namespace SetOpKind

def toSql : SetOpKind → String
  | .union     => "UNION"
  | .unionAll  => "UNION ALL"
  | .intersect => "INTERSECT"
  | .except    => "EXCEPT"

end SetOpKind

/-- Set operation over two queries with matching projected column types. -/
structure SetOpQuery (d : Dialect)
    {s1 s2 : Scope d} {c1 : List (ColRef s1)} {c2 : List (ColRef s2)} where
  op        : SetOpKind
  lhs       : Query d s1 c1
  rhs       : Query d s2 c2
  sameTypes : c1.map ColRef.ty = c2.map ColRef.ty := by decide
  capOk     : d.supports .setOps = true := by codd_feature

/-! ### Common Table Expressions (`WITH` / `WITH RECURSIVE`, SQL:1999 `T121`/`T131`) -/

structure CteDef (d : Dialect) where
  name      : String
  recursive : Bool := false
  sqlBody   : String
  params    : Array d.Wire := #[]
  capOk     : (if recursive then d.supports .recursiveCte else d.supports .cte) = true := by codd_feature

structure WithQuery (d : Dialect) (scope : Scope d) (cols : List (ColRef scope)) where
  ctes  : List (CteDef d)
  body  : Query d scope cols
  capOk : d.supports .cte = true := by codd_feature

/-! ### DML (`INSERT`, `UPDATE`, `DELETE`) -/

/-- A typed column-value assignment for `INSERT` or `UPDATE`. -/
structure ColAssign (d : Dialect) (t : Table d) where
  col : t.Col
  val : (t.colTy col).toType

/-- A typed `INSERT` statement with optional `RETURNING` (capability-gated). -/
structure InsertQuery (d : Dialect) (t : Table d) (returningCols : List t.Col := []) where
  assignments : List (ColAssign d t)
  nonEmpty    : assignments.length > 0 := by codd_nonempty
  distinct    : (assignments.map ColAssign.col).Nodup := by codd_nodup
  allRequired : t.requiredInsertCols.all (fun c => (assignments.map ColAssign.col).contains c) = true := by codd_insert_required
  returningOk : (returningCols.isEmpty || d.supports .returning) = true := by codd_feature

/-- A typed `UPDATE` statement with optional `WHERE` and `RETURNING`. -/
structure UpdateQuery (d : Dialect) (t : Table d) (returningCols : List t.Col := []) where
  assignments : List (ColAssign d t)
  nonEmpty    : assignments.length > 0 := by codd_nonempty
  distinct    : (assignments.map ColAssign.col).Nodup := by codd_nodup
  whereClause : Option (Expr d (Scope.single t) ⟨d.boolTy, false⟩) := none
  returningOk : (returningCols.isEmpty || d.supports .returning) = true := by codd_feature

/-- A typed `DELETE` statement with optional `WHERE` and `RETURNING`. -/
structure DeleteQuery (d : Dialect) (t : Table d) (returningCols : List t.Col := []) where
  whereClause : Option (Expr d (Scope.single t) ⟨d.boolTy, false⟩) := none
  returningOk : (returningCols.isEmpty || d.supports .returning) = true := by codd_feature

end Codd.Core
