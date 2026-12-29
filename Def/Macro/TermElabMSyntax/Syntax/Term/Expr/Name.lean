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
public import Def.Macro.OptionName.Syntax
public import Def.Macro.MetaMBool.Expr.Expr
@[expose] public section
open Lean
open Lean.Elab Lean.Elab.Term Lean.Meta


/-- `ℙ[π](a[t] | s[t])` whose measure is on the kernel codomain is the pmf at `a[t]`.
Trajectory measures are left for `desugarProbRA`. -/
meta partial def Expectation.Macro.rewriteKernelPmf
    (binder : Name) (α : Expr) (αStx : Term) (stx : Syntax) : TermElabM Syntax := do
  let measureOnAlpha (π : Term) : TermElabM Bool := do
    let measureTy ← mkAppM ``MeasureTheory.Measure #[α]
    try
      withoutModifyingState do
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
  let isBinder (xs : Array Term) : Bool :=
    xs.all fun e => Expectation.Macro.raHead e.raw == some binder
  let rec go (s : Syntax) : TermElabM Syntax := do
    let asPmf (π : Term) (arg : Term) : TermElabM Syntax := do
      let t ← `(ℙ[$π]((id : $αStx → $αStx) = $arg))
      return t.raw
    match s with
    | `(ℙ[$π]($xs:term,* | $[$y:term = $y0:term]∧*)) =>
      if isBinder xs.getElems && xs.getElems.size = 1 then
        if ← measureOnAlpha π then
          asPmf π xs.getElems[0]!
        else mapGo s
      else mapGo s
    | `(ℙ[$π]($xs:term,* | $_ys:term,*)) =>
      if isBinder xs.getElems && xs.getElems.size = 1 then
        if ← measureOnAlpha π then
          asPmf π xs.getElems[0]!
        else mapGo s
      else mapGo s
    | `(ℙ[$π]($xs:term,*)) =>
      if isBinder xs.getElems && xs.getElems.size = 1 then
        if ← measureOnAlpha π then
          let arg := xs.getElems[0]!
          let t ← `(ℙ[$π]((id : $αStx → $αStx) = $arg))
          return t.raw
        else mapGo s
      else mapGo s
    | _ => mapGo s
  go stx
where
  mapGo (s : Syntax) : TermElabM Syntax := do
    let args ← s.getArgs.mapM (Expectation.Macro.rewriteKernelPmf binder α αStx)
    return s.setArgs args
