module
public import Def.Macro.MacroMTerm.ArrayBool.Term.Term.ArraySyntax
public import Def.Macro.TermElabMListProdNameIdent.ArraySyntax
public import Def.Macro.MacroMTerm.Term.ListProdNameIdent
public import Def.Macro.Ident.Name.ArraySyntax
public import Def.Macro.MacroMSyntax.Syntax.ListProdNameIdent
public import Def.Macro.TermElabMArrayBool.Syntax.ArraySyntax
@[expose] public section
open Lean
open Lean.Elab Lean.Elab.Term Lean.Meta


/-- Elaborate one `𝔼` form. `build` receives the unpacked body.
Threads outer aliases through `desugarProbRA` so nested aliasable `ℙ` / `𝔼` RA sugar
(anywhere under the body, including under `𝕍𝕒𝕣`/`Cov`/`ℙ`) becomes observation form. -/
meta def Expectation.Macro.elabExpect (xs : Array Syntax) (body : Syntax)
    (build : Term → MacroM Term) : TermElabM Lean.Expr := do
  let aliases ← Expectation.Macro.mkOuterAliases xs
  let body' ← Lean.Elab.liftMacroM <| Expectation.Macro.desugarProbRA aliases body
  let mask ← Expectation.Macro.rebindMask xs body'
  let nest := Expectation.Macro.nestBinder xs `«integ»
  let unpacked ← Lean.Elab.liftMacroM <| Expectation.Macro.unpackRest xs nest ⟨body'⟩ mask
  let lam ← if mask.any id then
      `(fun $nest ↦ $unpacked)
    else
      `(fun _ ↦ $unpacked)
  let core ← Lean.Elab.liftMacroM <| build lam
  let wrapped ← Lean.Elab.liftMacroM <| Expectation.Macro.wrapAliases aliases core
  Lean.Elab.Term.elabTerm wrapped none
