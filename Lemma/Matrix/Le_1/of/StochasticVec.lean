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


@[path]
private lemma main
  {S : Type*} [Fintype S]
  {x : S → ℝ}
-- given
  (h₀ : StochasticVec x)
  (s : S) :
-- imply
  x s ≤ 1 := by
-- proof
  rw [← h₀.rowsum]
  apply Finset.single_le_sum (fun z _ => h₀.nonneg z) (Finset.mem_univ s)


-- created on 2026-09-19
-- updated on 2026-10-26
