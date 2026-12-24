import Lean
import Codd.Core.Standard

namespace Codd.Core.Tactics

open Lean Elab Tactic Meta

/--
Tries `decide`, and on failure throws a domain-specific Codd diagnostic message
instead of a raw `failed to synthesize Decidable` / `decide reduced to false` error.
-/
private def decideOrError (label : String) : TacticM Unit := do
  let goal ← getMainGoal
  let goalType ← goal.getType
  try
    evalTactic (← `(tactic| (try simp only [List.map, List.length]) <;> decide))
  catch _ =>
    let goalFmt ← ppExpr goalType
    throwError "Codd SQL invariant violation ({label}):\n  {goalFmt}"

elab "codd_nonempty" : tactic =>
  decideOrError "projection or key list must be non-empty"

elab "codd_nodup" : tactic =>
  decideOrError "duplicate column in SELECT projection"

elab "codd_in_keys" : tactic =>
  decideOrError "column is not in GROUP BY keys"

elab "codd_disjoint_aliases" : tactic =>
  decideOrError "duplicate table alias in JOIN"

elab "codd_feature" : tactic =>
  decideOrError "SQL feature is not supported by the target dialect"

elab "codd_insert_required" : tactic =>
  decideOrError "INSERT is missing a required non-nullable column (no default/generated)"

end Codd.Core.Tactics
