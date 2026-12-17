module
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
public import Lemma.Fin.RothRidoutComplement.eq.Sub.of.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary Fin


@[path]
private lemma main
  {m : ℕ}
  {r : Fin m → ℕ}
  {k : RothMvIndex m}
-- given
  (h₀ : ∀ h : Fin m, k h ≤ r[h.1]'h.isLt)
  (μ ν : ℝ) :
-- imply
  μ * rothMvWeight r k + ν * rothMvWeight r (rothRidoutComplement r k) =
    ∑ h : Fin m, (μ * (k h : ℝ) / r[h.1]'h.isLt + ν * ((r[h.1]'h.isLt - k h : ℕ) : ℝ) / r[h.1]'h.isLt) := by
-- proof
  unfold rothMvWeight
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  set s := r
  have h₁ : k h ≤ s h := h₀ h
  rw [RothRidoutComplement.eq.Sub.of.RothMvIndex, Nat.cast_sub h₁]
  rw [Nat.cast_sub (h₀ h)]
  have h₂ : s[h.1]'h.isLt = s h := rfl
  rw [h₂]
  ring


-- created on 2026-10-21
-- updated on 2026-12-17
