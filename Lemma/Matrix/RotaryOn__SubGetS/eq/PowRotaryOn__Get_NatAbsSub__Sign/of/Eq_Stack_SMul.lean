import Syntax.LinearAlgebra.Matrix.Notation
import Syntax.LinearAlgebra.Matrix.Pow
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Def.LinearAlgebra.Matrix.Rotary
import Lemma.Fin.NatAbsSub.eq.Sub.of.Ge
import Lemma.Fin.NatAbsSub.eq.Sub.of.Le
import Lemma.Fin.SignSub.eq.Neg1.of.Lt
import Lemma.Fin.SignSub.eq.One.of.Gt
import Lemma.Fin.SignSub.eq.Zero.of.Eq
import Lemma.Nat.CoeSub.eq.SubCoeS.of.Ge
import Lemma.Nat.ValSub.eq.SubValS.of.Ge
open Fin Nat
open scoped Matrix


/--
For a linear angle schedule \(\theta_i = i \tau\), the relative rotation between tokens \(j\) and
\(i\) is the rotary matrix of the signed relative position, for any coordinate pairing:
\(R(\theta_j - \theta_i) = R(\theta_{|j - i|})^{\operatorname{sgn}(j - i)}\).

Negation, inversion and the zero case are supplied by the caller, which is what makes this
shared between the half-split `Matrix.rotary` and the interleaved `Matrix.rotary'`.
-/
@[path]
private lemma main
  {n d : ℕ}
  {u v : Fin d → Fin (d + d)}
  {τ : Fin d → ℝ}
  {θ : ℝ ^ [n, d]}
  {i j : Fin n}
  {hneg : ∀ g : Fin d → ℝ, Matrix.rotaryOn u v (-g) = (Matrix.rotaryOn u v g)ᵀ}
  {hinv : ∀ g : Fin d → ℝ, (Matrix.rotaryOn u v g)⁻¹ = (Matrix.rotaryOn u v g)ᵀ}
  {hzero : Matrix.rotaryOn u v 0 = 1}
-- given
  (hθ : θ = [i < n] ((i : ℝ) • τ)) :
-- imply
  Matrix.rotaryOn u v (θ[j] - θ[i]) =
    Matrix.rotaryOn u v θ[(⟨(j - i : ℤ).natAbs, by grind⟩ : Fin n)] ^ (j - i : ℤ).sign := by
-- proof
  have hθ' : ∀ k : Fin n, θ[k] = (k : ℝ) • τ := by
    intro k
    rw [hθ]
    rfl
  obtain hlt | heq | hgt := lt_trichotomy j i
  ·
    have hidx : (⟨(j - i : ℤ).natAbs, by grind⟩ : Fin n) = i - j :=
      NatAbsSub.eq.Sub.of.Le (le_of_lt hlt)
    rw [SignSub.eq.Neg1.of.Lt hlt, hidx, Matrix.zpow_neg_one]
    have hs : ((j : ℝ) - (i : ℝ)) = -(((i - j : Fin n) : ℝ)) := by
      rw [ValSub.eq.SubValS.of.Ge (le_of_lt hlt),
        CoeSub.eq.SubCoeS.of.Ge (Z := ℝ) (le_of_lt hlt)]
      ring
    have hR : θ[j] - θ[i] = -θ[i - j] := by
      simp only [hθ', ← sub_smul]
      rw [hs]
      simp [neg_smul]
    rw [hR, hneg _]
    exact (hinv _).symm
  ·
    rw [SignSub.eq.Zero.of.Eq heq, zpow_zero, heq, sub_self, hzero]
  ·
    have hidx : (⟨(j - i : ℤ).natAbs, by grind⟩ : Fin n) = j - i :=
      NatAbsSub.eq.Sub.of.Ge (le_of_lt hgt)
    rw [SignSub.eq.One.of.Gt hgt, hidx, zpow_one]
    congr 1
    simp only [hθ', ← sub_smul]
    rw [ValSub.eq.SubValS.of.Ge (le_of_lt hgt),
      CoeSub.eq.SubCoeS.of.Ge (Z := ℝ) (le_of_lt hgt)]


-- created on 2026-11-28
