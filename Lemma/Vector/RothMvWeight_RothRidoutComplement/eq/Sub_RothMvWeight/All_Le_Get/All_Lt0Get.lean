module
public import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
public import Theorem.GetElem.EqGet.Fin.FunctionFin
public import Lemma.Vector.RothRidoutComplement.eq.Sub.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary Fin Vector


/--
attribute generated:
- [path](?lemma=Vector.RothMvWeight_RothRidoutComplement.eq.Sub_RothMvWeight.All_Le_Get.All_Lt0Get)

[roth_ridout_weight_complement](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  {m : ℕ}
  {r : Fin m → ℕ} {i : RothMvIndex m}
-- given
  (h_r : ∀ h : Fin m, r[h] > 0)
  (h_i : ∀ h : Fin m, i h ≤ r[h]) :
-- imply
  rothMvWeight r (rothRidoutComplement r i) = m - rothMvWeight r i :=
-- proof
  calc
    _ = ∑ h, (1 - (i h : ℝ) / r[h]) := by
      apply Finset.sum_congr rfl
      intro h _
      rw [RothRidoutComplement.eq.Sub.RothMvIndex]
      have hrfl : r[h.1]'h.isLt = r h := rfl
      rw [hrfl]
      simp only [GetElem.fin] at h_i ⊢
      rw [Nat.cast_sub (h_i h)]
      have hr0 : (r[h] : ℝ) ≠ 0 := by exact_mod_cast (h_r h).ne'
      simp only [GetElem.fin] at hr0
      field_simp
    _ = (m : ℝ) - rothMvWeight r i := by
      rw [Finset.sum_sub_distrib]
      simp [rothMvWeight]


-- created on 2026-10-21
-- updated on 2026-12-21
