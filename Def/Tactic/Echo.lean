module

public import Mathlib.Tactic
public import Def.Lean.Expr.Parser
public import Def.Lean.PrettyPrinter.Json

@[expose] public section

open Lean Elab.Tactic Meta
set_option linter.unusedVariables false


-- print(_.values().__iter__().__next__())

def logInfo (hypId : Name) (hypType : TacticM Lean.Expr) (goal : Bool := false) := do
  let expr ← Expr.toExpr (← hypType) [] 0
  let line := ((← getFileMap).toPosition ((← getRef).getPos?.getD 0)).line
  let source : System.FilePath := ← getFileName
  let outputDir ← IO.getEnv "LEAN_ECHO_JSON_DIR"
  let stem := match outputDir with
    | some dir => (System.FilePath.mk dir / source.fileName.getD source.toString).toString
    | none => source.toString
  let outputStem := s!"{stem}.{line}"
  let mut eventStem := outputStem
  let mut index := 1
  while (← (System.FilePath.mk s!"{eventStem}.txt").pathExists) ||
      (← (System.FilePath.mk s!"{eventStem}.json").pathExists) do
    eventStem := s!"{outputStem}.{index}"
    index := index + 1
  IO.FS.writeFile (System.FilePath.mk s!"{eventStem}.txt")
    (expr.latex_tagged hypId (if goal then "red" else "green"))
  IO.FS.writeFile (System.FilePath.mk s!"{eventStem}.json") expr.toJson.compress
