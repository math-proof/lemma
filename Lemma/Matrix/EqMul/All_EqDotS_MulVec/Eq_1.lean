import Def.Matrix.Matrix
import Syntax.LinearAlgebra.Matrix.Pow
import Theorem.Matrix.EqGet.Type
open Matrix
open scoped Matrix


/--
A rotation family that sends the zero angle to the identity and preserves the rotated dot product is
additive in the angle: \(R(\varphi) R(\psi) = R(\varphi + \psi)\).
-/
@[path]
private lemma main
  [Field α]
  {d : ℕ}
  {ℛ : (Fin d → α) → α ^ [d + d, d + d]}
-- given
  (hzero : ℛ 0 = 1)
  (hdot : ∀ φ ψ q k,
    ℛ φ *ᵥ q ⬝ᵥ ℛ ψ *ᵥ k = q ⬝ᵥ ℛ (ψ - φ) *ᵥ k)
  (φ ψ : Fin d → α) :
-- imply
  ℛ φ * ℛ ψ = ℛ (φ + ψ) := by
-- proof
  have hmat : ∀ M N : α ^ [d + d, d + d],
      (∀ q k, q ⬝ᵥ M *ᵥ k = q ⬝ᵥ N *ᵥ k) → M = N := by
    intro M N h
    ext i j
    simpa using h (Pi.single i 1) (Pi.single j 1)
  have htrans : ∀ φ : Fin d → α, (ℛ φ)ᵀ = ℛ (-φ) := by
    intro φ
    refine hmat _ _ fun q k => ?_
    have h := hdot φ 0 q k
    rw [hzero, Matrix.one_mulVec, zero_sub] at h
    conv_lhs => rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact h
  have hsum : ℛ φ * ℛ ψ = ℛ (ψ + φ) := by
    refine hmat _ _ fun q k => ?_
    have h := hdot (-φ) ψ q k
    rw [sub_neg_eq_add] at h
    calc
      _ = q ⬝ᵥ ℛ φ *ᵥ ℛ ψ *ᵥ k := by
        conv_lhs => rw [← Matrix.mulVec_mulVec]
      _ = q ᵥ* ℛ φ ⬝ᵥ ℛ ψ *ᵥ k := by
        conv_lhs => rw [Matrix.dotProduct_mulVec]
      _ = (ℛ φ)ᵀ *ᵥ q ⬝ᵥ ℛ ψ *ᵥ k := by
        conv_lhs => rw [← Matrix.mulVec_transpose]
      _ = ℛ (-φ) *ᵥ q ⬝ᵥ ℛ ψ *ᵥ k := by
        conv_lhs => rw [htrans φ]
      _ = q ⬝ᵥ ℛ (ψ + φ) *ᵥ k := h
  rw [hsum, add_comm ψ φ]


-- created on 2026-12-12
