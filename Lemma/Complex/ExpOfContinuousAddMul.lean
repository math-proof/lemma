module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Analysis.SpecialFunctions.ExpOfContinuousAddMul
open scoped Interval Topology
open MetaMathlibExt


/--
[ExpOfContinuousAddMul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/ExpOfContinuousAddMul.lean)
-/
@[path]
private lemma main
  {f : ℝ → ℂ}
-- given
  (hf : Continuous f)
  (hzero : f 0 = 1)
  (hadd : ∀ r : ℝ, ∀ s : ℝ, f (r + s) = f r * f s) :
-- imply
  ∃ L : ℂ, ∀ r : ℝ, f r = Complex.exp ((r : ℂ) * L) :=
-- proof
  exists_eq_exp_mul_of_continuous_add_mul f hf hzero hadd


-- created on 2026-10-11
-- updated on 2026-12-07
