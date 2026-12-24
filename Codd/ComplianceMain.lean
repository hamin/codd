import Codd.Compliance

def main : IO Unit := do
  let md := Codd.Compliance.renderComplianceMarkdown
  IO.FS.writeFile "COMPLIANCE.md" md
  IO.println "Generated COMPLIANCE.md successfully."
