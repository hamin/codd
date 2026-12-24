import Codd

/-!
Compile-time negative tests proving that illegal SQL queries are rejected by Lean's
type checker with domain-specific Codd diagnostics.
-/

namespace Tests.Negative

open Codd.Core Codd.Dialect Codd.Sql Codd.Codec Codd.Repo

def_table NegUsers (dialect := Ansi99) (sql := "users") where
  id     : .int  @sql("id")     @pk @generated
  name   : .text @sql("name")
  email  : .text @sql("email")  @nullable

def_table NegOrders (dialect := Ansi99) (sql := "orders") where
  id     : .int @sql("id")      @pk @generated
  userId : .int @sql("user_id")
  total  : .int @sql("total")

-- 1. Duplicate column in SELECT projection must fail
#check_failure
  (from_ NegUsers |>.selectCols [NegUsers.id, NegUsers.id])

-- 2. Empty SELECT projection must fail
#check_failure
  (from_ NegUsers |>.selectCols [])

-- 3. Unguarded nullable column in WHERE must fail to typecheck
#check_failure
  (NegUsers.query
    |>.selectCols [.id]
    |>.where_ (fun u => .eq (u .email) "a@b.com"))

-- 4. Column not in GROUP BY keys must fail
#check_failure
  (from_ NegOrders
    |>.groupByCols [NegOrders.userId]
    |>.select [aggKey (ColRef.ofSingle NegOrders.total)])

-- 5. Duplicate table alias in JOIN must fail
#check_failure
  (fromAs NegUsers "u"
    |>.innerJoin NegOrders "u" (fun s => .eq (s.col "u" NegUsers .id) (s.col "u" NegOrders .userId)))

-- 6. Using SQL:2016 JSON_VALUE on ANSI SQL:1999 dialect must fail
#check_failure
  (Expr.jsonValue (d := Ansi99) (scope := Scope.single NegUsers)
    (ok := by codd_feature) (.lit ⟨.json, false⟩ "{}") "$.a")

-- 7. Using RETURNING on ANSI SQL:1999 dialect must fail
#check_failure
  (insertInto NegUsers [assign NegUsers.name "Alice"] (returningCols := [NegUsers.id]))

-- 8. Missing required non-nullable column in INSERT must fail
#check_failure
  (insertInto NegUsers [assign NegUsers.email (some "a@b.com")])

-- 9. PatchField.clear on a non-nullable column must fail to typecheck
#check_failure
  ({ name := .clear } : NegUsersPatch)

end Tests.Negative
