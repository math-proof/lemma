module
public import Def.Macro.OptionSyntax.Syntax
@[expose] public section
open Lean


/-- `a[t]` → `a t` so observation RHS works after path unpack (no GetElem on bare `ℕ → α`). -/
meta def Expectation.Macro.getElemAsApp (e : Syntax) : MacroM Term := do
  match Expectation.Macro.asGetElem e with
  | some ge =>
      let coll : Term := ⟨ge[0]⟩
      let idx : Term := ⟨ge[2]⟩
      `($coll $idx)
  | none => pure ⟨e⟩
