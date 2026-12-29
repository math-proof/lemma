import Initialize.Tactic.Attr.Basic
import Syntax.Term.Pow_Prod
open scoped Matrix


@[path]
private lemma main
  {n : ℕ}
  {A : ℝ ^ (n × n)}
-- given
  (x b : Fin n → ℝ)
  (c : ℝ)
  (h₀ : (A + Aᵀ).det ≠ 0) :
-- imply
  let S := A + Aᵀ
  let h := S⁻¹ *ᵥ b
  c + b ⬝ᵥ x + x ⬝ᵥ (A *ᵥ x) =
    (x + h) ⬝ᵥ (A *ᵥ (x + h)) + (c - h ⬝ᵥ (A *ᵥ h)) := by
-- proof
  intro S h
  have hunit : IsUnit S.det := isUnit_iff_ne_zero.mpr h₀
  have hSb : S *ᵥ h = b := by
    simp [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hcross : x ⬝ᵥ (A *ᵥ h) + h ⬝ᵥ (A *ᵥ x) = b ⬝ᵥ x := by
    have hx : x ⬝ᵥ (A *ᵥ h) = (A *ᵥ h) ⬝ᵥ x := dotProduct_comm _ _
    have hh : h ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ h) ⬝ᵥ x := by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    rw [hx, hh, ← add_dotProduct, ← Matrix.add_mulVec, hSb]
  have hexp : (x + h) ⬝ᵥ (A *ᵥ (x + h)) =
      x ⬝ᵥ (A *ᵥ x) + x ⬝ᵥ (A *ᵥ h) + h ⬝ᵥ (A *ᵥ x) + h ⬝ᵥ (A *ᵥ h) := by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    abel
  rw [hexp]
  calc
    _ = c + (x ⬝ᵥ (A *ᵥ h) + h ⬝ᵥ (A *ᵥ x)) + x ⬝ᵥ (A *ᵥ x) := by
      rw [hcross]
    _ = x ⬝ᵥ (A *ᵥ x) + x ⬝ᵥ (A *ᵥ h) + h ⬝ᵥ (A *ᵥ x) + h ⬝ᵥ (A *ᵥ h) + (c - h ⬝ᵥ (A *ᵥ h)) := by
      abel


-- created on 2023-04-30
-- updated on 2026-10-26
