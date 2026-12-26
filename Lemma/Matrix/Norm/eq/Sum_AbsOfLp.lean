import Initialize.Tactic.Attr.Basic
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Matrix.Basic
import Class.Data.Set.Add
import Class.Data.Nat.GCD.Intfunc
import Theorem.Probability.Process.StochasticProcessTypes
import Def.Probability.Process.StochasticProcessTypes
import Instance.ClosedUnderAdd.Return_times
import Instance.StochasticVec.VecMul
import Instance.StochasticVec.Type.uniform_distribution
open WithLp


@[path]
private lemma main
  {S : Type*} [Fintype S]
-- given
  (f : l1Space S) :
-- imply
  ‖f‖ = ∑ s, |f.ofLp s| := by
-- proof
  simpa using (PiLp.norm_eq_sum (f := f))

-- created on 2026-09-19
