import Lemma.Hyperreal.XEqMulS.of.XEq.Imp_XEqInvS
import Lemma.Vector.Dot
import Lemma.Vector.XEqSumS.of.XEq.OrAll_NotInfinite
open Hyperreal Vector Nat


@[path]
private lemma main
  {a b c : List.Vector ℝ* n}
-- given
  (h_xinfty : ∀ i : Fin n, (c[i] → ∞) → a[i]⁻¹ ≈ b[i]⁻¹)
  (h_or : (∀ i : Fin n, ¬((b * c)[i] → ∞)) ∨ b * c ≥ 0 ∨ b * c ≤ 0)
  (h : a ≈ b) :
-- imply
  a ⬝ᵥ c ≈ b ⬝ᵥ c := by
-- proof
  rw [Dot.eq.SumMul, Dot.eq.SumMul]
  apply XEqSumS.of.XEq.OrAll_NotInfinite h_or
  refine Vector.XEq.of.All_XEqGetS.fin ?_
  intro i
  rw [GetMul.eq.MulGetS.fin a c i, GetMul.eq.MulGetS.fin b c i]
  exact XEqMulS.of.XEq.Imp_XEqInvS (All_XEqGetS.of.XEq.fin h i) (h_xinfty i)

@[path]
private lemma Fun
  {a b c : Fin n → ℝ*}
-- given
  (h_xinfty : ∀ i : Fin n, (c[i] → ∞) → a[i]⁻¹ ≈ b[i]⁻¹)
  (h_or : (∀ i : Fin n, ¬((b * c)[i] → ∞)) ∨ 0 ≤ b * c ∨ 0 ≥ b * c)
  (h : a ≈ b) :
-- imply
  a ⬝ᵥ c ≈ b ⬝ᵥ c := by
-- proof
  rw [Dot.eq.SumMul.fun a c, Dot.eq.SumMul.fun b c]
  apply XEqSumS.of.XEq.OrAll_NotInfinite.fun
  · exact h_or
  ·
    intro i
    exact XEqMulS.of.XEq.Imp_XEqInvS (h i) (h_xinfty i)

@[path]
private lemma left
  {a b c : List.Vector ℝ* n}
-- given
  (h_xinfty : ∀ i : Fin n, (c[i] → ∞) → a[i]⁻¹ ≈ b[i]⁻¹)
  (h_or : (∀ i : Fin n, ¬((c * b)[i] → ∞)) ∨ c * b ≥ 0 ∨ c * b ≤ 0)
  (h : a ≈ b) :
-- imply
  c ⬝ᵥ a ≈ c ⬝ᵥ b := by
-- proof
  rw [Dot.comm]
  conv_rhs => rw [Dot.comm]
  rw [_root_.mul_comm] at h_or
  apply main h_xinfty h_or h

@[path]
private lemma Fun_left
  {a b c : Fin n → ℝ*}
-- given
  (h_xinfty : ∀ i : Fin n, (c[i] → ∞) → a[i]⁻¹ ≈ b[i]⁻¹)
  (h_or : (∀ i : Fin n, ¬((c * b)[i] → ∞)) ∨ 0 ≤ c * b ∨ 0 ≥ c * b)
  (h : a ≈ b) :
-- imply
  c ⬝ᵥ a ≈ c ⬝ᵥ b := by
-- proof
  rw [Dot.fun c a, Dot.fun c b]
  rw [_root_.mul_comm] at h_or
  exact Fun h_xinfty h_or h


-- created on 2026-07-29
-- updated on 2026-12-09
