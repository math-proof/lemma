module
public import Def.Macro.MetaMOptionExpr.Expr
public import Def.Macro.TermElabMListProdNameIdent
public import Def.Macro.TermElabMSyntax.Syntax.Term.Expr.Name
public import Def.Macro.TermElabMListProdNameIdent.ArraySyntax
public import Def.Macro.MacroMTerm.Term.ListProdNameIdent
public import Def.Macro.MacroMSyntax.Syntax.ListProdNameIdent
@[expose] public section
open Lean
open Lean.Elab Lean.Elab.Term Lean.Meta


/-- `𝔼[a : μ](body)` when `a : ℕ → Ω → α` and `μ : Measure α`.
The sample is one action; `a[t]` in `body` reads that action, and
`ℙ[M θ](a[t] | s[t])` is the trajectory conditional at the sample.
A `ℙ` whose measure is already on `α` (the proposal kernel) is the pmf at the sample. -/
meta def Expectation.Macro.elabKernelExpect (x : Ident) (π : Term) (body : Term) :
    TermElabM (Option Expr) := do
  let some ld := (← getLCtx).findFromUserName? x.getId | return none
  let ty ← instantiateMVars (← inferType ld.toExpr)
  let some α ← Expectation.Macro.funProcessCodomain ty | return none
  let measureTy ← mkAppM ``MeasureTheory.Measure #[α]
  let fits ← try
    withoutModifyingState do
      -- `M[x] θ` (GetElem) fails `elabTerm` with expected type `@Measure α`
      -- when the `MeasurableSpace` instance is still a metavar; fall back to
      -- unguided elaboration, which already infers `Measure α`.
      let e ← try
          elabTerm π (some measureTy)
        catch _ =>
          elabTerm π none
      synthesizeSyntheticMVarsNoPostponing
      if e.hasSorry then
        pure false
      else
        Expectation.Macro.measureCarrierDefEq (← inferType e) measureTy
  catch _ =>
    pure false
  if !fits then
    return none
  let own ← Expectation.Macro.mkOuterAliases #[x]
  let discovered ← Expectation.Macro.outerAliasesFromCtx
  let aliases := discovered.filter (fun p => !own.any (fun q => q.1 == p.1)) ++ own
  let αStx ← PrettyPrinter.delab α
  let bodyPre ← Expectation.Macro.rewriteKernelPmf x.getId α αStx body
  let body' ← Lean.Elab.liftMacroM <| Expectation.Macro.desugarProbRA aliases bodyPre
  let bodyTerm : Term := ⟨body'⟩
  let u := mkIdent `«act»
  let lam ← `(fun $u => let $x := fun _ : ℕ => $u; $bodyTerm)
  let idRV ← `((id : $αStx → $αStx))
  let core ← `(Expectation.ofRV $π $idRV $lam)
  let wrapped ← Lean.Elab.liftMacroM <| Expectation.Macro.wrapAliases own core
  return some (← elabTerm wrapped none)
