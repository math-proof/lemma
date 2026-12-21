module
public import Lemma.Vector.PowRothCentered.le.Div14.RothBox.All_Lt0
open MathlibExt.NumberTheory.RothAuxiliary Fin Vector


/--
[rothCentered_sq_sum_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  {m : ℕ}
  {r : Fin m → ℕ}
-- given
  (h_r : ∀ h : Fin m, r[h] > 0)
  (h : Fin m) :
-- imply
  ∑ j : RothBox r, rothCentered r j h ^ 2 ≤
    (Fintype.card (RothBox r) : ℝ) / 4 :=
-- proof
  calc
    _ ≤ ∑ _ : RothBox r, (1 : ℝ) / 4 := by
      gcongr with j
      apply PowRothCentered.le.Div14.RothBox.All_Lt0 h_r
    _ = (Fintype.card (RothBox r) : ℝ) / 4 := by
      simp [div_eq_mul_inv]


-- created on 2026-10-21
-- updated on 2026-12-21
