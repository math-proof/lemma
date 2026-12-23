import Initialize.Tactic.Attr.Basic
import Syntax.LinearAlgebra.Matrix.Pow
open Matrix


@[path]
private lemma main
  {n m : ℕ}
  {L S : ℝ ^ [n, n]}
  {M T : ℝ ^ [m, m]}
  {E F : ℝ ^ [n, m]}
-- given
  (h₀ : IsUnit S.det)
  (h₁ : IsUnit T.det)
  (h₂ : Matrix.fromBlocks L E Eᵀ M = (Matrix.fromBlocks S F Fᵀ T)⁻¹) :
-- imply
  L = (S - F * T⁻¹ * Fᵀ)⁻¹ ∧ M = (T - Fᵀ * S⁻¹ * F)⁻¹ ∧
    E = -S⁻¹ * F * M ∧ Eᵀ = -T⁻¹ * Fᵀ * L := by
-- proof
  if h₃ : IsUnit (Matrix.fromBlocks S F Fᵀ T).det then
    let _ := S.invertibleOfIsUnitDet h₀
    let _ := T.invertibleOfIsUnitDet h₁
    let _ := Matrix.invertibleOfIsUnitDet _ h₃
    have h1 : IsUnit (S - F * ⅟T * Fᵀ).det := by
      have := h₃
      rw [Matrix.det_fromBlocks₂₂] at this
      exact isUnit_of_mul_isUnit_right this
    have h2 : IsUnit (T - Fᵀ * ⅟S * F).det := by
      have := h₃
      rw [Matrix.det_fromBlocks₁₁] at this
      exact isUnit_of_mul_isUnit_right this
    let _ := Matrix.invertibleOfIsUnitDet _ h1
    let _ := Matrix.invertibleOfIsUnitDet _ h2
    have e1 := Matrix.invOf_fromBlocks₂₂_eq S F Fᵀ T
    have e2 := Matrix.invOf_fromBlocks₁₁_eq S F Fᵀ T
    simp only [Matrix.invOf_eq_nonsing_inv] at e1 e2
    obtain ⟨a1, b1, c1, d1⟩ := Matrix.fromBlocks_inj.mp (h₂.trans e1)
    obtain ⟨a2, b2, c2, d2⟩ := Matrix.fromBlocks_inj.mp (h₂.trans e2)
    refine ⟨a1, d2, ?_, ?_⟩
    · rw [b2, d2, Matrix.neg_mul, Matrix.neg_mul]
    · rw [c1, a1, Matrix.neg_mul, Matrix.neg_mul]
  else
    have hzero : (Matrix.fromBlocks S F Fᵀ T)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ h₃
    rw [hzero, ← Matrix.fromBlocks_zero] at h₂
    obtain ⟨a, b, c, d⟩ := Matrix.fromBlocks_inj.mp h₂
    let _ := S.invertibleOfIsUnitDet h₀
    let _ := T.invertibleOfIsUnitDet h₁
    have s1 : ¬IsUnit (S - F * T⁻¹ * Fᵀ).det := by
      intro hu
      apply h₃
      rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]
      exact h₁.mul hu
    have s2 : ¬IsUnit (T - Fᵀ * S⁻¹ * F).det := by
      intro hu
      apply h₃
      rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
      exact h₀.mul hu
    rw [Matrix.nonsing_inv_apply_not_isUnit _ s1, Matrix.nonsing_inv_apply_not_isUnit _ s2, a, c, b, d]
    simp


-- created on 2023-04-30
