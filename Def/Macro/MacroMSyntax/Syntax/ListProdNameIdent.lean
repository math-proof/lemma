module
public import Def.Syntax.MacroMOptionSyntax.ListProdNameIdent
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


/-- Walk `stx` rewriting aliasable nested `ℙ` / `𝔼` RA sugar to observation form.
Called from every `𝔼` elaborator that builds outer aliases (including partial forms);
`mapChildren` descends into arbitrary operators (`𝕍𝕒𝕣`, `Cov`, apps, …), so nested
`𝔼[…](b | ys,*)` is rewritten whenever *some* ancestor threaded `aliases`. -/
meta partial def Expectation.Macro.desugarProbRA (aliases : List (Name × Ident)) (stx : Syntax) :
    MacroM Syntax := do
  if aliases.isEmpty then
    return stx
  let rec go (s : Syntax) : MacroM Syntax := do
    if let some s' ← s.rewriteNestedExpectRA aliases then
      mapChildren s'
    else
      match s with
      -- `ℙ[π](a[t] = u | s[t])` under `𝔼[s]`: the conditioner is an integrated
      -- process, so this is the scalar `ℙ[π](a[t] = u | s₀ t = s t)`, not `condProbRA`.
      -- Tried before the RA form `ℙ[π](xs | ys)`, which also matches this syntax.
      | `(ℙ[$π]($[$x:term = $x0:term]∧* | $ys:term,*)) =>
          let ysA := ys.getElems
          if ysA.all (fun e => Expectation.Macro.isAliasable aliases e) then
            let y ← ysA.mapM (Expectation.Macro.applyAlias aliases)
            let y0 ← ysA.mapM Expectation.Macro.getElemAsApp
            match y.size with
            | 0 => Macro.throwError "ℙ[…](… | …) requires at least one conditioning term"
            | 1 => `(ℙ[$π]($[$x:term = $x0:term]∧* | $(y[0]!) = $(y0[0]!)))
            | _ =>
                let yHead := y[0]!
                let y0Head := y0[0]!
                let yRest := y.extract 1 y.size
                let y0Rest := y0.extract 1 y0.size
                `(ℙ[$π]($[$x:term = $x0:term]∧* | $yHead = $y0Head ∧ $[$yRest:term = $y0Rest:term]∧*))
          else
            mapChildren s
      | `(ℙ[$π]($xs:term,* | $ys:term,*)) =>
          let xsA := xs.getElems
          let ysA := ys.getElems
          if xsA.all (fun e => Expectation.Macro.isAliasable aliases e) &&
              ysA.all (fun e => Expectation.Macro.isAliasable aliases e) then
            let x ← xsA.mapM (Expectation.Macro.applyAlias aliases)
            let x0 ← xsA.mapM Expectation.Macro.getElemAsApp
            let y ← ysA.mapM (Expectation.Macro.applyAlias aliases)
            let y0 ← ysA.mapM Expectation.Macro.getElemAsApp
            `(ℙ[$π]($[$x:term = $x0:term]∧* | $[$y:term = $y0:term]∧*))
          else
            mapChildren s
      | `(ℙ[$π]($xs:term,* | $[$y:term = $y0:term]∧*)) =>
          let xsA := xs.getElems
          if xsA.all (fun e => Expectation.Macro.isAliasable aliases e) then
            let x ← xsA.mapM (Expectation.Macro.applyAlias aliases)
            let x0 ← xsA.mapM Expectation.Macro.getElemAsApp
            `(ℙ[$π]($[$x:term = $x0:term]∧* | $[$y:term = $y0:term]∧*))
          else
            mapChildren s
      | `(ℙ[$π]($xs:term,*)) =>
          let xsA := xs.getElems
          if xsA.all (fun e => Expectation.Macro.isAliasable aliases e) then
            let x ← xsA.mapM (Expectation.Macro.applyAlias aliases)
            let x0 ← xsA.mapM Expectation.Macro.getElemAsApp
            `(ℙ[$π]($[$x:term = $x0:term]∧*))
          else
            mapChildren s
      | _ => mapChildren s
  go stx
where
  mapChildren (s : Syntax) : MacroM Syntax := do
    let args ← s.getArgs.mapM (desugarProbRA aliases)
    return s.setArgs args
