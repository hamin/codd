import Lake
open Lake DSL

package codd where
  version := v!"0.1.0"

@[default_target]
lean_lib «Codd.Core» where
  roots := #[`Codd.Core]

lean_lib «Codd.Dialect» where
  roots := #[`Codd.Dialect]

lean_lib «Codd.Sql» where
  roots := #[`Codd.Sql]

lean_lib «Codd.Codec» where
  roots := #[`Codd.Codec]

lean_lib «Codd.Repo» where
  roots := #[`Codd.Repo]

lean_lib «Codd.Compliance» where
  roots := #[`Codd.Compliance]

@[default_target]
lean_lib Codd where
  roots := #[`Codd]

/-! ### Optional Native Drivers (strictly isolated from pure libraries) -/

target sqlite_ffi.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "sqlite_ffi.o"
  let srcJob ← inputTextFile <| pkg.dir / "Codd" / "Driver" / "Sqlite" / "ffi.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString, "-O2", "-fPIC"]
  buildO oFile srcJob weakArgs #[] "cc" getLeanTrace

extern_lib codd_sqlite_ffi pkg := do
  let ffiO ← sqlite_ffi.o.fetch
  let name := nameToStaticLib "codd_sqlite_ffi"
  buildStaticLib (pkg.staticLibDir / name) #[ffiO]

lean_lib «Codd.Driver.Sqlite» where
  roots := #[`Codd.Driver.Sqlite]
  extraDepTargets := #[`codd_sqlite_ffi]
  moreLinkArgs := #["-L/opt/homebrew/opt/sqlite/lib", "-lsqlite3"]

target postgres_ffi.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "postgres_ffi.o"
  let srcJob ← inputTextFile <| pkg.dir / "Codd" / "Driver" / "Postgres" / "ffi.c"
  let weakArgs := #[
    "-I", (← getLeanIncludeDir).toString,
    "-I/opt/homebrew/opt/libpq/include",
    "-I/usr/include/postgresql",
    "-O2", "-fPIC"
  ]
  buildO oFile srcJob weakArgs #[] "cc" getLeanTrace

extern_lib codd_postgres_ffi pkg := do
  let ffiO ← postgres_ffi.o.fetch
  let name := nameToStaticLib "codd_postgres_ffi"
  buildStaticLib (pkg.staticLibDir / name) #[ffiO]

lean_lib «Codd.Driver.Postgres» where
  roots := #[`Codd.Driver.Postgres]
  extraDepTargets := #[`codd_postgres_ffi]
  moreLinkArgs := #["-L/opt/homebrew/opt/libpq/lib", "-lpq"]

/-! ### Executables & Test Suite -/

lean_lib Tests where
  roots := #[`Tests]

@[test_driver]
lean_exe codd_tests where
  root := `Tests.Main
  moreLinkArgs := #["-L/opt/homebrew/opt/sqlite/lib", "-lsqlite3"]

lean_exe codd_compliance where
  root := `Codd.ComplianceMain
