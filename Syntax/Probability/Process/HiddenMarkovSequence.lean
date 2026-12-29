module
public meta import Lean
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public meta import Syntax.Term.Var
public meta import Theorem.Probability.JointRv.AsRV
public meta import Syntax.Term.Expect_Cond_AndEqS
public meta import Syntax.Term.Expect_Cond_Joint
public meta import Syntax.Term.Expect_Cond_Eq
public meta import Syntax.Data.List
public import Def.Data.List.List.Basic
public import Instance.Analysis.Real.Numbers
public import Notation.Fun
public import Instance.Probability.Process.HiddenMarkovSequence
public meta section
open Lean


syntax:max (name := tuplePrefixSlice) (priority := high)
  "(" term ", " term,+ ")" noWs "[:" withoutPosition(term:60) "]" : term

macro_rules (kind := tuplePrefixSlice)
  | `(($x, $ys,*)[:$n]) => do
    let comps ← (#[x] ++ ys.getElems).mapM fun z => `($z i)
    let tuple : Term ← if comps.size ≤ 3 then
        `(($(comps[0]!), $(comps.extract 1 comps.size),*))
      else
        comps.pop.foldrM (fun c acc => `(JointRandomSymbol $c $acc)) comps.back!
    `(fun ω (i : Fin $n) ↦ $tuple ω)
