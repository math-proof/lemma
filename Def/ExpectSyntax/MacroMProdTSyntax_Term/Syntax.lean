module
@[expose] public section
open Lean


/-- Head `ident` and index `term` of an `expectSlice` node `x[i]`. -/
meta def ExpectSyntax.sliceParts (s : Syntax) : MacroM (TSyntax `ident × Term) := do
  if s.getNumArgs < 3 then
    Macro.throwError "expectSlice: expected ident [ term ]"
  pure (⟨s[0]⟩, ⟨s[2]⟩)
