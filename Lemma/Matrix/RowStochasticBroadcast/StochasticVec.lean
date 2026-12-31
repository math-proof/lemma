import Initialize.Tactic.Attr.Basic
import Def.Probability.Process.StochasticProcessTypes.Part2


@[path]
private lemma main
  {S : Type*} [Fintype S]
  {ν : S → ℝ}
-- given
  (h₀ : StochasticVec ν) :
-- imply
  RowStochastic (broadcast ν : Matrix S S ℝ) := by
-- proof
  constructor
  intro i
  convert h₀
  funext j
  simp [broadcast]


-- created on 2026-09-24
-- updated on 2026-12-31
