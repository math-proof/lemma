module
public import Def.NumberTheory.RothAuxiliary.Part6
open MathlibExt.NumberTheory.RothAuxiliary


/--
[rothZeroBox_mem_low](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  [NeZero (m : ℕ)]
  {γ : ℝ}
-- given
  (h_γ : γ < 1 / 2)
  (r : Fin m → ℕ) :
-- imply
  rothZeroBox r ∈ rothLowIndices r γ := by
-- proof
  simp only [rothLowIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hprod : (0 : ℝ) < m * (1 / 2 - γ) := mul_pos hmR (sub_pos.mpr h_γ)
  simpa [rothWeight, rothZeroBox] using hprod


-- created on 2026-10-21
-- updated on 2026-12-21
