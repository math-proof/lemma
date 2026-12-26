module
public import Initialize.Tactic.Attr.Basic
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Basic
public import Class.Data.Set.Add
public import Class.Data.Nat.GCD.Intfunc
public import Theorem.Probability.Process.StochasticProcessTypes
public import Def.Probability.Process.StochasticProcessTypes
public import Instance.ClosedUnderAdd.Return_times
public import Instance.StochasticVec.VecMul
public import Instance.StochasticVec.Type.uniform_distribution
public section


@[path]
private lemma main
  [Fintype S]
  {μ : S → ℝ}
  {P : Matrix S S ℝ}
-- given
  (h₀ : RowStochastic P)
  (h₁ : StochasticVec μ) :
-- imply
  ∑ i, ∑ j, μ i * P i j = 1 :=
-- proof
  calc
    _ = ∑ i, μ i * ∑ j, P i j := by
      simp [Finset.mul_sum]
    _ = ∑ i, μ i := by
      simp [fun i => (h₀.stochastic i).rowsum]
    _ = 1 := h₁.rowsum


-- created on 2026-09-19
-- updated on 2026-11-30
