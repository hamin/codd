namespace Codd.Core

/-- Supported ISO/IEC 9075 SQL standard editions (SQL:1999 baseline). -/
inductive SqlStandard where
  | sql99
  | sql2003
  | sql2008
  | sql2011
  | sql2016
  | sql2023
  deriving DecidableEq, Repr, BEq

namespace SqlStandard

def rank : SqlStandard → Nat
  | .sql99   => 1999
  | .sql2003 => 2003
  | .sql2008 => 2008
  | .sql2011 => 2011
  | .sql2016 => 2016
  | .sql2023 => 2023

def label : SqlStandard → String
  | .sql99   => "SQL:1999"
  | .sql2003 => "SQL:2003"
  | .sql2008 => "SQL:2008"
  | .sql2011 => "SQL:2011"
  | .sql2016 => "SQL:2016"
  | .sql2023 => "SQL:2023"

def all : List SqlStandard :=
  [.sql99, .sql2003, .sql2008, .sql2011, .sql2016, .sql2023]

instance : LE SqlStandard where
  le a b := a.rank ≤ b.rank

instance : DecidableLE SqlStandard := fun a b =>
  inferInstanceAs (Decidable (a.rank ≤ b.rank))

instance : ToString SqlStandard where
  toString := label

end SqlStandard

/--
ISO/IEC 9075 SQL features and well-known vendor extensions used to gate
dialect capabilities at compile time and generate compliance matrices.
-/
inductive SqlFeature where
  -- SQL:1999 baseline
  | joinedTable       -- F401: Extended joined table
  | outerJoin         -- F402: LEFT / RIGHT OUTER JOIN
  | fullOuterJoin     -- F401-04: FULL OUTER JOIN
  | cte               -- T121: WITH (excluding RECURSIVE)
  | recursiveCte      -- T131: Recursive query
  | caseExpr          -- F261: CASE expression
  | distinct          -- E071: SELECT DISTINCT
  | setOps            -- F302 / F304: UNION / INTERSECT / EXCEPT
  | booleanType       -- T031: BOOLEAN data type
  | groupByHaving     -- E091: GROUP BY and HAVING
  | isDistinctFrom    -- T151: DISTINCT predicate (IS DISTINCT FROM)
  | similarTo         -- T141: SIMILAR TO predicate
  -- SQL:2003
  | windowFunctions   -- T611: Elementary OLAP / Window functions
  | merge             -- F312: MERGE statement
  | identityCols      -- T174: Identity columns
  -- SQL:2008 / SQL:2011
  | nullsOrdering     -- F851: NULLS FIRST / NULLS LAST
  | fetchFirst        -- F857: FETCH FIRST n ROWS ONLY
  | offsetClause      -- F856: OFFSET n ROWS
  -- SQL:2016 (SQL/JSON)
  | jsonValue         -- T821: JSON_VALUE
  | jsonQuery         -- T822: JSON_QUERY
  | jsonExists        -- T823: JSON_EXISTS
  | jsonObject        -- T824: JSON_OBJECT
  | jsonArray         -- T825: JSON_ARRAY
  | jsonTable         -- T826: JSON_TABLE
  -- SQL:2023
  | jsonDataType      -- T814: Native JSON data type
  | anyValueAgg       -- T626: ANY_VALUE aggregate function
  -- Vendor extensions
  | returning         -- RETURNING clause on INSERT/UPDATE/DELETE
  | distinctOn        -- PostgreSQL DISTINCT ON
  | ilike             -- PostgreSQL ILIKE
  | upsertOnConflict  -- ON CONFLICT DO UPDATE / DO NOTHING
  | jsonbOps          -- PostgreSQL JSONB operators (->, ->>, @>)
  | limitClause       -- LIMIT / OFFSET syntax (Postgres, SQLite, MySQL)
  deriving DecidableEq, Repr, BEq

structure FeatureInfo where
  feature  : SqlFeature
  isoCode  : Option String
  name     : String
  standard : Option SqlStandard
  deriving DecidableEq, Repr

namespace SqlFeature

def info : SqlFeature → FeatureInfo
  -- SQL:1999
  | .joinedTable      => ⟨.joinedTable,      some "F401",    "Extended joined table",             some .sql99⟩
  | .outerJoin        => ⟨.outerJoin,        some "F402",    "LEFT / RIGHT OUTER JOIN",           some .sql99⟩
  | .fullOuterJoin    => ⟨.fullOuterJoin,    some "F401-04", "FULL OUTER JOIN",                   some .sql99⟩
  | .cte              => ⟨.cte,              some "T121",    "WITH (CTE)",                        some .sql99⟩
  | .recursiveCte     => ⟨.recursiveCte,     some "T131",    "WITH RECURSIVE",                    some .sql99⟩
  | .caseExpr         => ⟨.caseExpr,         some "F261",    "CASE expression",                   some .sql99⟩
  | .distinct         => ⟨.distinct,         some "E071",    "SELECT DISTINCT",                   some .sql99⟩
  | .setOps           => ⟨.setOps,           some "F302",    "UNION / INTERSECT / EXCEPT",        some .sql99⟩
  | .booleanType      => ⟨.booleanType,      some "T031",    "BOOLEAN data type",                 some .sql99⟩
  | .groupByHaving    => ⟨.groupByHaving,    some "E091",    "GROUP BY and HAVING",               some .sql99⟩
  | .isDistinctFrom   => ⟨.isDistinctFrom,   some "T151",    "IS DISTINCT FROM",                  some .sql99⟩
  | .similarTo        => ⟨.similarTo,        some "T141",    "SIMILAR TO predicate",              some .sql99⟩
  -- SQL:2003
  | .windowFunctions  => ⟨.windowFunctions,  some "T611",    "Window functions (OVER)",           some .sql2003⟩
  | .merge            => ⟨.merge,            some "F312",    "MERGE statement",                   some .sql2003⟩
  | .identityCols     => ⟨.identityCols,     some "T174",    "Identity columns",                  some .sql2003⟩
  -- SQL:2008 / SQL:2011
  | .nullsOrdering    => ⟨.nullsOrdering,    some "F851",    "NULLS FIRST / NULLS LAST",          some .sql2008⟩
  | .fetchFirst       => ⟨.fetchFirst,       some "F857",    "FETCH FIRST n ROWS ONLY",           some .sql2008⟩
  | .offsetClause     => ⟨.offsetClause,     some "F856",    "OFFSET n ROWS",                     some .sql2008⟩
  -- SQL:2016
  | .jsonValue        => ⟨.jsonValue,        some "T821",    "JSON_VALUE",                        some .sql2016⟩
  | .jsonQuery        => ⟨.jsonQuery,        some "T822",    "JSON_QUERY",                        some .sql2016⟩
  | .jsonExists       => ⟨.jsonExists,       some "T823",    "JSON_EXISTS",                       some .sql2016⟩
  | .jsonObject       => ⟨.jsonObject,       some "T824",    "JSON_OBJECT",                       some .sql2016⟩
  | .jsonArray        => ⟨.jsonArray,        some "T825",    "JSON_ARRAY",                        some .sql2016⟩
  | .jsonTable        => ⟨.jsonTable,        some "T826",    "JSON_TABLE",                        some .sql2016⟩
  -- SQL:2023
  | .jsonDataType     => ⟨.jsonDataType,     some "T814",    "Native JSON data type",             some .sql2023⟩
  | .anyValueAgg      => ⟨.anyValueAgg,      some "T626",    "ANY_VALUE aggregate",               some .sql2023⟩
  -- Vendor extensions
  | .returning        => ⟨.returning,        none,           "RETURNING clause",                  none⟩
  | .distinctOn       => ⟨.distinctOn,       none,           "DISTINCT ON",                       none⟩
  | .ilike            => ⟨.ilike,            none,           "ILIKE case-insensitive match",      none⟩
  | .upsertOnConflict => ⟨.upsertOnConflict, none,           "ON CONFLICT upsert",                none⟩
  | .jsonbOps         => ⟨.jsonbOps,         none,           "JSONB operators",                   none⟩
  | .limitClause      => ⟨.limitClause,      none,           "LIMIT / OFFSET clause",             none⟩

def all : List SqlFeature :=
  [ .joinedTable, .outerJoin, .fullOuterJoin, .cte, .recursiveCte, .caseExpr,
    .distinct, .setOps, .booleanType, .groupByHaving, .isDistinctFrom, .similarTo,
    .windowFunctions, .merge, .identityCols,
    .nullsOrdering, .fetchFirst, .offsetClause,
    .jsonValue, .jsonQuery, .jsonExists, .jsonObject, .jsonArray, .jsonTable,
    .jsonDataType, .anyValueAgg,
    .returning, .distinctOn, .ilike, .upsertOnConflict, .jsonbOps, .limitClause ]

end SqlFeature

/-- Whether a given ISO SQL standard includes `f` in its baseline feature set. -/
def SqlStandard.supportsFeature (std : SqlStandard) (f : SqlFeature) : Bool :=
  match f.info.standard with
  | some intro => intro.rank ≤ std.rank
  | none       => false

end Codd.Core
