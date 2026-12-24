import Tests.SqlRenderTests
import Tests.Compliance.Standards
import Tests.Negative.IllegalQueries
import Tests.SqliteIntegrationTests

def main : IO Unit := do
  IO.println s!"Running Codd v{Codd.version} test suite..."
  Tests.SqlRenderTests.run
  Tests.Compliance.run
  Tests.SqliteIntegrationTests.run
  IO.println "All Codd tests passed!"
