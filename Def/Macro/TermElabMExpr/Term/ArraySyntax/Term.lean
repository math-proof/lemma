module
public import Syntax.Term.Prob_Brace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Def.Probability.SymbolicProbability
public meta import Syntax.Probability.Probability.LiftRV
public import Def.Probability.JointRv
public import Def.Macro.MacroMTerm.ArraySyntax
public import Syntax.Term.Prob_Joint
public import Syntax.Term.Prob_CondJointS
public import Syntax.Term.Prob_Cond_AndEqS
public import Syntax.Term.Prob_AndEqS
public import Syntax.Term.Prob_CondAndSEqS
public import Syntax.Term.Prob_CondAndEqS
@[expose] public section
open Lean
open Lean.Elab Lean.Elab.Term Lean.Meta


/-- Elaborate `stx` as `fun ω ↦ let y := y ω; …; stx`, sampling only the free RVs `ys`.
Inlines those `let`s so the result matches the handwritten
`fun ω ↦ 𝔼[xs : π](… y ω …)`. -/
meta def Expectation.Macro.elabLiftedExpect (π : Term) (ys : Array Syntax) (stx : Term) :
    TermElabM Expr := withFreshMacroScope do
  let μe ← elabTerm π none
  let μty ← whnf (← instantiateMVars (← inferType μe))
  unless μty.isAppOfArity ``MeasureTheory.Measure 2 do
    throwError "𝔼: {μe} is not a measure"
  let Ω := μty.appFn!.appArg!
  let mut binds : Array (Ident × Bool) := #[]
  for y in ys do
    let some (fv, []) ← resolveLocalName y.getId | continue
    let ty ← instantiateMVars (← inferType fv)
    let some proc := (← LiftRV.kind Ω ty) | continue
    binds := binds.push (⟨y⟩, proc)
  if binds.isEmpty then throwError "𝔼: no free random variable to sample in {stx}"
  let mut body : Term := stx
  for (id, proc) in binds.reverse do
    body ← if proc then `(let $id := fun k ↦ $id k ω; $body)
      else `(let $id := $id ω; $body)
  let e ← Lean.Elab.Term.elabTerm (← `(fun (ω : $(← exprToSyntax Ω)) ↦ $body)) none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let e ← lambdaBoundedTelescope e 1 fun xs b => do
    let mut b := b
    for _ in binds do
      match b with
      | .letE _ _ v b' _ => b := b'.instantiateBetaRevRange 0 1 #[v]
      | _ => throwError "𝔼: unexpected elaboration result {b}"
    mkLambdaFVars xs b
  match e with
  | .lam _ t b bi => return .lam `ω t b bi
  | e => return e
