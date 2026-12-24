import Codd.Core.Table

namespace Codd.Core

/-- A single aliased table binding in a query's `FROM` scope. -/
structure ScopeEntry (d : Dialect) where
  alias    : String
  table    : Table d
  nullable : Bool := false

/-- The ordered list of aliased table bindings visible to a query. -/
abbrev Scope (d : Dialect) := List (ScopeEntry d)

/-- Supported SQL join types (SQL:1999 `F401`/`F402`). -/
inductive JoinKind where
  | inner
  | left
  | right
  | full
  deriving DecidableEq, Repr, BEq

namespace JoinKind

def toSql : JoinKind → String
  | .inner => "INNER JOIN"
  | .left  => "LEFT JOIN"
  | .right => "RIGHT JOIN"
  | .full  => "FULL OUTER JOIN"

end JoinKind

namespace Scope

@[reducible] def single {d : Dialect} (t : Table d) (alias : String := t.name) : Scope d :=
  [{ alias := alias, table := t, nullable := false }]

def aliases {d : Dialect} (s : Scope d) : List String :=
  s.map (·.alias)

@[reducible] def markNullable {d : Dialect} : Scope d → Scope d
  | []              => []
  | ⟨a, t, _⟩ :: es => ⟨a, t, true⟩ :: markNullable es

@[reducible] def append {d : Dialect} : Scope d → Scope d → Scope d
  | [],      r => r
  | e :: es, r => e :: append es r

/-- Combine two scopes according to the NULL-introduction semantics of `JoinKind`. -/
@[reducible] def merge {d : Dialect} (kind : JoinKind) (l r : Scope d) : Scope d :=
  match kind with
  | .inner => append l r
  | .left  => append l (markNullable r)
  | .right => append (markNullable l) r
  | .full  => append (markNullable l) (markNullable r)

/-- Two scopes have disjoint aliases (no ambiguous table alias in joins). -/
def DisjointAliases {d : Dialect} (l r : Scope d) : Prop :=
  (l.aliases ++ r.aliases).Nodup

instance {d : Dialect} (l r : Scope d) : Decidable (DisjointAliases l r) :=
  inferInstanceAs (Decidable (l.aliases ++ r.aliases).Nodup)

end Scope

/--
A statically typed reference to a column within a `Scope d`.
Uses a `Fin scope.length` index instead of nested `Sum.inl (Sum.inr ...)`,
giving O(1) equality, clean `Nodup` proofs, and automatic NULL propagation
from outer joins.
-/
structure ColRef {d : Dialect} (scope : Scope d) where
  idx : Fin scope.length
  col : (scope.get idx).table.Col

namespace ColRef

@[reducible] def entry {d : Dialect} {scope : Scope d} (r : ColRef scope) : ScopeEntry d :=
  scope.get r.idx

def alias {d : Dialect} {scope : Scope d} (r : ColRef scope) : String :=
  r.entry.alias

def colSql {d : Dialect} {scope : Scope d} (r : ColRef scope) : String :=
  r.entry.table.colSql r.col

@[reducible] def ty {d : Dialect} {scope : Scope d} (r : ColRef scope) : ColTy d :=
  match (scope.get r.idx).nullable with
  | false => (scope.get r.idx).table.colTy r.col
  | true  => ((scope.get r.idx).table.colTy r.col).makeNullable

def qualifiedSql {d : Dialect} {scope : Scope d} (r : ColRef scope) : String :=
  let e := scope.get r.idx
  s!"{d.quoteIdent e.alias}.{d.quoteIdent (e.table.colSql r.col)}"

def renderSql {d : Dialect} {scope : Scope d} (r : ColRef scope) : String :=
  if scope.length == 1 then
    d.quoteIdent (r.entry.table.colSql r.col)
  else
    r.qualifiedSql

instance {d : Dialect} {scope : Scope d} : DecidableEq (ColRef scope) := fun a b =>
  if h : a.idx = b.idx then
    match (scope.get b.idx).table.decEq (h ▸ a.col) b.col with
    | isTrue hc  => isTrue (by cases a; cases b; simp at h; subst h; simp at hc; subst hc; rfl)
    | isFalse hc => isFalse (by intro heq; cases heq; exact hc rfl)
  else
    isFalse (by intro heq; cases heq; exact h rfl)

instance {d : Dialect} {scope : Scope d} : Repr (ColRef scope) where
  reprPrec r _ :=
    let e := scope.get r.idx
    s!"{e.alias}.{e.table.colSql r.col}"

/-- Construct a `ColRef` for a single-table scope without repeating the alias. -/
@[reducible] def ofSingle {d : Dialect} {t : Table d} {alias : String} (c : t.Col) :
    ColRef [{ alias := alias, table := t, nullable := false }] :=
  { idx := ⟨0, Nat.zero_lt_succ 0⟩, col := c }

end ColRef

/--
Typeclass resolving an alias string in a concrete `Scope d` to its `Fin` index
and underlying `Table d`. Enables `ref "u" Users.id` in multi-table joins and
self-joins without manual `Fin` or `Sum` plumbing.
-/
class HasAlias {d : Dialect} (scope : Scope d) (alias : String)
    (table : outParam (Table d)) (nullable : outParam Bool) where
  idx : Fin scope.length
  eqEntry : scope.get idx = { alias := alias, table := table, nullable := nullable }

instance (priority := high) {d : Dialect} {a : String} {t : Table d} {n : Bool}
    {rest : Scope d} :
    HasAlias ({ alias := a, table := t, nullable := n } :: rest) a t n where
  idx := ⟨0, Nat.zero_lt_succ _⟩
  eqEntry := rfl

instance {d : Dialect} {e : ScopeEntry d} {rest : Scope d}
    {a : String} {t : Table d} {n : Bool} [h : HasAlias rest a t n] :
    HasAlias (e :: rest) a t n where
  idx := h.idx.succ
  eqEntry := h.eqEntry

/-- Build a `ColRef scope` by alias name and table column. -/
@[reducible] def colRef {d : Dialect} {scope : Scope d} (alias : String) {t : Table d} {n : Bool}
    [h : HasAlias scope alias t n] (c : t.Col) : ColRef scope :=
  { idx := h.idx
    col := by
      have heq : (scope.get h.idx).table = t := congrArg ScopeEntry.table h.eqEntry
      exact heq.symm ▸ c }

end Codd.Core
