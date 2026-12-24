import Codd.Core.Scope
import Codd.Core.Tactics

namespace Codd.Core

/-! ### Ordering Primitives -/

inductive OrderDir where
  | asc
  | desc
  deriving DecidableEq, Repr, BEq

inductive NullsOrder where
  | default
  | nullsFirst
  | nullsLast
  deriving DecidableEq, Repr, BEq

/-! ### Scalar Expressions with 3-Valued SQL NULL Propagation -/

mutual

inductive Expr (d : Dialect) (scope : Scope d) : ColTy d → Type where
  | col : (r : ColRef scope) → Expr d scope r.ty
  | lit : (ct : ColTy d) → ct.toType → Expr d scope ct
  | null : (ty : d.Ty) → Expr d scope ⟨ty, true⟩
  -- Equality & comparison (NULL-propagating)
  | eq : {b : d.Ty} → {n1 n2 : Bool} →
      Expr d scope ⟨b, n1⟩ → Expr d scope ⟨b, n2⟩ → [SqlEq d b] → Expr d scope ⟨d.boolTy, n1 || n2⟩
  | neq : {b : d.Ty} → {n1 n2 : Bool} →
      Expr d scope ⟨b, n1⟩ → Expr d scope ⟨b, n2⟩ → [SqlEq d b] → Expr d scope ⟨d.boolTy, n1 || n2⟩
  | lt : {b : d.Ty} → {n1 n2 : Bool} →
      Expr d scope ⟨b, n1⟩ → Expr d scope ⟨b, n2⟩ → [SqlOrd d b] → Expr d scope ⟨d.boolTy, n1 || n2⟩
  | le : {b : d.Ty} → {n1 n2 : Bool} →
      Expr d scope ⟨b, n1⟩ → Expr d scope ⟨b, n2⟩ → [SqlOrd d b] → Expr d scope ⟨d.boolTy, n1 || n2⟩
  | gt : {b : d.Ty} → {n1 n2 : Bool} →
      Expr d scope ⟨b, n1⟩ → Expr d scope ⟨b, n2⟩ → [SqlOrd d b] → Expr d scope ⟨d.boolTy, n1 || n2⟩
  | ge : {b : d.Ty} → {n1 n2 : Bool} →
      Expr d scope ⟨b, n1⟩ → Expr d scope ⟨b, n2⟩ → [SqlOrd d b] → Expr d scope ⟨d.boolTy, n1 || n2⟩
  -- Arithmetic (NULL-propagating)
  | add : {b : d.Ty} → {n1 n2 : Bool} →
      Expr d scope ⟨b, n1⟩ → Expr d scope ⟨b, n2⟩ → [SqlNumeric d b] → Expr d scope ⟨b, n1 || n2⟩
  | sub : {b : d.Ty} → {n1 n2 : Bool} →
      Expr d scope ⟨b, n1⟩ → Expr d scope ⟨b, n2⟩ → [SqlNumeric d b] → Expr d scope ⟨b, n1 || n2⟩
  | mul : {b : d.Ty} → {n1 n2 : Bool} →
      Expr d scope ⟨b, n1⟩ → Expr d scope ⟨b, n2⟩ → [SqlNumeric d b] → Expr d scope ⟨b, n1 || n2⟩
  | div : {b : d.Ty} → {n1 n2 : Bool} →
      Expr d scope ⟨b, n1⟩ → Expr d scope ⟨b, n2⟩ → [SqlNumeric d b] → Expr d scope ⟨b, n1 || n2⟩
  -- Boolean connectives (require non-nullable boolean operands)
  | and : Expr d scope ⟨d.boolTy, false⟩ → Expr d scope ⟨d.boolTy, false⟩ →
      Expr d scope ⟨d.boolTy, false⟩
  | or : Expr d scope ⟨d.boolTy, false⟩ → Expr d scope ⟨d.boolTy, false⟩ →
      Expr d scope ⟨d.boolTy, false⟩
  | not : Expr d scope ⟨d.boolTy, false⟩ → Expr d scope ⟨d.boolTy, false⟩
  -- NULL handling
  | isNull : {b : d.Ty} → Expr d scope ⟨b, true⟩ → Expr d scope ⟨d.boolTy, false⟩
  | isNotNull : {b : d.Ty} → Expr d scope ⟨b, true⟩ → Expr d scope ⟨d.boolTy, false⟩
  | isDistinctFrom : {b : d.Ty} → {n1 n2 : Bool} →
      (ok : d.supports .isDistinctFrom = true := by codd_feature) →
      Expr d scope ⟨b, n1⟩ → Expr d scope ⟨b, n2⟩ → [SqlEq d b] → Expr d scope ⟨d.boolTy, false⟩
  | coalesce : {b : d.Ty} → Expr d scope ⟨b, true⟩ → Expr d scope ⟨b, false⟩ →
      Expr d scope ⟨b, false⟩
  -- Text & range predicates
  | like : {b : d.Ty} → {n1 n2 : Bool} →
      Expr d scope ⟨b, n1⟩ → Expr d scope ⟨b, n2⟩ → [SqlText d b] → Expr d scope ⟨d.boolTy, n1 || n2⟩
  | ilike : {b : d.Ty} → {n1 n2 : Bool} →
      (ok : d.supports .ilike = true := by codd_feature) →
      Expr d scope ⟨b, n1⟩ → Expr d scope ⟨b, n2⟩ → [SqlText d b] → Expr d scope ⟨d.boolTy, n1 || n2⟩
  | between : {b : d.Ty} → {n1 n2 n3 : Bool} →
      Expr d scope ⟨b, n1⟩ → Expr d scope ⟨b, n2⟩ → Expr d scope ⟨b, n3⟩ → [SqlOrd d b] →
      Expr d scope ⟨d.boolTy, n1 || n2 || n3⟩
  | inList : {b : d.Ty} → {n : Bool} →
      Expr d scope ⟨b, n⟩ → ExprList d scope ⟨b, false⟩ → [SqlEq d b] → Expr d scope ⟨d.boolTy, n⟩
  -- SQL:1999 F261 CASE expression
  | caseWhen : {ct : ColTy d} →
      (ok : d.supports .caseExpr = true := by codd_feature) →
      CaseBranches d scope ct →
      Expr d scope ct →
      Expr d scope ct
  -- Explicit CAST
  | cast : {src : d.Ty} → {n : Bool} → (dst : d.Ty) →
      Expr d scope ⟨src, n⟩ → [SqlCast d src dst] → Expr d scope ⟨dst, n⟩
  -- SQL:2016 SQL/JSON expressions (T821, T822, T823)
  | jsonValue : {j : d.Ty} → {n : Bool} →
      (ok : d.supports .jsonValue = true := by codd_feature) →
      Expr d scope ⟨j, n⟩ → (path : String) → [SqlJson d j] → Expr d scope ⟨d.textTy, true⟩
  | jsonQuery : {j : d.Ty} → {n : Bool} →
      (ok : d.supports .jsonQuery = true := by codd_feature) →
      Expr d scope ⟨j, n⟩ → (path : String) → [SqlJson d j] → Expr d scope ⟨j, true⟩
  | jsonExists : {j : d.Ty} → {n : Bool} →
      (ok : d.supports .jsonExists = true := by codd_feature) →
      Expr d scope ⟨j, n⟩ → (path : String) → [SqlJson d j] → Expr d scope ⟨d.boolTy, n⟩

inductive ExprList (d : Dialect) (scope : Scope d) : ColTy d → Type where
  | nil  : {ct : ColTy d} → ExprList d scope ct
  | cons : {ct : ColTy d} → Expr d scope ct → ExprList d scope ct → ExprList d scope ct

inductive CaseBranches (d : Dialect) (scope : Scope d) : ColTy d → Type where
  | nil  : {ct : ColTy d} → CaseBranches d scope ct
  | cons : {ct : ColTy d} → Expr d scope ⟨d.boolTy, false⟩ → Expr d scope ct →
      CaseBranches d scope ct → CaseBranches d scope ct

end

def ExprList.ofList {d : Dialect} {scope : Scope d} {ct : ColTy d} :
    List (Expr d scope ct) → ExprList d scope ct
  | []      => .nil
  | e :: es => .cons e (ExprList.ofList es)

def CaseBranches.ofList {d : Dialect} {scope : Scope d} {ct : ColTy d} :
    List (Expr d scope ⟨d.boolTy, false⟩ × Expr d scope ct) → CaseBranches d scope ct
  | []           => .nil
  | (c, v) :: bs => .cons c v (CaseBranches.ofList bs)

/-- An `ORDER BY` specification item. -/
structure OrderItem (d : Dialect) (scope : Scope d) where
  ct    : ColTy d
  expr  : Expr d scope ct
  dir   : OrderDir := .asc
  nulls : NullsOrder := .default

/-! ### Aggregate Expressions (`GROUP BY` / `HAVING`) -/

inductive AggExpr (d : Dialect) (scope : Scope d) (keys : List (ColRef scope)) :
    ColTy d → Type where
  | key : (r : ColRef scope) → (inKeys : r ∈ keys := by codd_in_keys) →
      AggExpr d scope keys r.ty
  | countAll : AggExpr d scope keys ⟨d.intTy, false⟩
  | count : {ct : ColTy d} → Expr d scope ct → AggExpr d scope keys ⟨d.intTy, false⟩
  | sum : {b : d.Ty} → {n : Bool} → [SqlNumeric d b] →
      Expr d scope ⟨b, n⟩ → AggExpr d scope keys ⟨b, true⟩
  | avg : {b : d.Ty} → {n : Bool} → [SqlNumeric d b] →
      Expr d scope ⟨b, n⟩ → AggExpr d scope keys ⟨b, true⟩
  | min : {b : d.Ty} → {n : Bool} → [SqlOrd d b] →
      Expr d scope ⟨b, n⟩ → AggExpr d scope keys ⟨b, true⟩
  | max : {b : d.Ty} → {n : Bool} → [SqlOrd d b] →
      Expr d scope ⟨b, n⟩ → AggExpr d scope keys ⟨b, true⟩
  -- SQL:2023 T626 ANY_VALUE
  | anyValue : {ct : ColTy d} →
      (ok : d.supports .anyValueAgg = true := by codd_feature) →
      Expr d scope ct → AggExpr d scope keys ct
  | lit : (ct : ColTy d) → ct.toType → AggExpr d scope keys ct
  | eq : {b : d.Ty} → {n1 n2 : Bool} → [SqlEq d b] →
      AggExpr d scope keys ⟨b, n1⟩ → AggExpr d scope keys ⟨b, n2⟩ →
      AggExpr d scope keys ⟨d.boolTy, n1 || n2⟩
  | gt : {b : d.Ty} → {n1 n2 : Bool} → [SqlOrd d b] →
      AggExpr d scope keys ⟨b, n1⟩ → AggExpr d scope keys ⟨b, n2⟩ →
      AggExpr d scope keys ⟨d.boolTy, n1 || n2⟩
  | ge : {b : d.Ty} → {n1 n2 : Bool} → [SqlOrd d b] →
      AggExpr d scope keys ⟨b, n1⟩ → AggExpr d scope keys ⟨b, n2⟩ →
      AggExpr d scope keys ⟨d.boolTy, n1 || n2⟩
  | lt : {b : d.Ty} → {n1 n2 : Bool} → [SqlOrd d b] →
      AggExpr d scope keys ⟨b, n1⟩ → AggExpr d scope keys ⟨b, n2⟩ →
      AggExpr d scope keys ⟨d.boolTy, n1 || n2⟩
  | le : {b : d.Ty} → {n1 n2 : Bool} → [SqlOrd d b] →
      AggExpr d scope keys ⟨b, n1⟩ → AggExpr d scope keys ⟨b, n2⟩ →
      AggExpr d scope keys ⟨d.boolTy, n1 || n2⟩
  | and : AggExpr d scope keys ⟨d.boolTy, false⟩ →
      AggExpr d scope keys ⟨d.boolTy, false⟩ →
      AggExpr d scope keys ⟨d.boolTy, false⟩
  | or : AggExpr d scope keys ⟨d.boolTy, false⟩ →
      AggExpr d scope keys ⟨d.boolTy, false⟩ →
      AggExpr d scope keys ⟨d.boolTy, false⟩
  | isNotNull : {b : d.Ty} → AggExpr d scope keys ⟨b, true⟩ →
      AggExpr d scope keys ⟨d.boolTy, false⟩
  | coalesce : {b : d.Ty} → AggExpr d scope keys ⟨b, true⟩ →
      AggExpr d scope keys ⟨b, false⟩ →
      AggExpr d scope keys ⟨b, false⟩

/-- A projected item in a `GroupedQuery`, with an optional column alias. -/
structure AggItem (d : Dialect) (scope : Scope d) (keys : List (ColRef scope)) where
  ct    : ColTy d
  expr  : AggExpr d scope keys ct
  alias : Option String := none

/-! ### SQL:2003 Window Functions (`T611`) -/

structure WindowSpec (d : Dialect) (scope : Scope d) where
  partitionBy : List (ColRef scope) := []
  orderBy     : List (OrderItem d scope) := []

inductive WindowExpr (d : Dialect) (scope : Scope d) : ColTy d → Type where
  | rowNumber : (ok : d.supports .windowFunctions = true := by codd_feature) →
      WindowSpec d scope → WindowExpr d scope ⟨d.intTy, false⟩
  | rank : (ok : d.supports .windowFunctions = true := by codd_feature) →
      WindowSpec d scope → WindowExpr d scope ⟨d.intTy, false⟩
  | denseRank : (ok : d.supports .windowFunctions = true := by codd_feature) →
      WindowSpec d scope → WindowExpr d scope ⟨d.intTy, false⟩
  | sumOver : {b : d.Ty} → {n : Bool} → [SqlNumeric d b] →
      (ok : d.supports .windowFunctions = true := by codd_feature) →
      Expr d scope ⟨b, n⟩ → WindowSpec d scope → WindowExpr d scope ⟨b, true⟩
  | countOver : {ct : ColTy d} →
      (ok : d.supports .windowFunctions = true := by codd_feature) →
      Expr d scope ct → WindowSpec d scope → WindowExpr d scope ⟨d.intTy, false⟩

/-- A general projection item allowing scalar expressions or window functions. -/
inductive SelectExpr (d : Dialect) (scope : Scope d) : ColTy d → Type where
  | expr   : {ct : ColTy d} → Expr d scope ct → SelectExpr d scope ct
  | window : {ct : ColTy d} → WindowExpr d scope ct → SelectExpr d scope ct

structure SelectItem (d : Dialect) (scope : Scope d) where
  ct    : ColTy d
  item  : SelectExpr d scope ct
  alias : Option String := none

end Codd.Core
