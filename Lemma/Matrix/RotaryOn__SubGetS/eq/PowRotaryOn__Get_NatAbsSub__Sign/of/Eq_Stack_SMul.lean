import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Def.FunctionFin_Real.Matrix_Fin_Real
import Instance.LinearAlgebra.Matrix.SignPow
import Lemma.Fin.Eq_Sub.Ge
import Lemma.Fin.Eq_Sub.Le
import Lemma.Fin.SignSub.eq.Neg1.Lt
import Lemma.Fin.EqSignSub.Gt
import Lemma.Fin.EqSignSub.Eq
import Lemma.Nat.CoeSub.eq.SubCoeS.of.Ge
import Lemma.Nat.ValSub.eq.SubValS.of.Ge
open Fin Nat
open scoped Matrix


/--
For a linear angle schedule \(\theta_i = i \tau\), the relative rotation between tokens \(j\) and
\(i\) is the rotary matrix of the signed relative position, for any coordinate pairing:
\(R(\theta_j - \theta_i) = R(\theta_{|j - i|})^{\operatorname{sgn}(j - i)}\).

Negation, inversion and the zero case are supplied by the caller, which is what makes this
shared between the half-split `Function.rotary` and the interleaved `Function.rotary'`.
-/
@[path]
private lemma main
  {n d : ℕ}
  {u v : Fin d → Fin (d + d)}
  {τ : Fin d → ℝ}
  {θ : ℝ ^ (n × d)}
  {i j : Fin n}
  {hneg : ∀ g : Fin d → ℝ, (-g).rotaryOn u v = (g.rotaryOn u v)ᵀ}
  {hinv : ∀ g : Fin d → ℝ, (g.rotaryOn u v)⁻¹ = (g.rotaryOn u v)ᵀ}
  {hzero : (0 : Fin d → ℝ).rotaryOn u v = 1}
-- given
  (hθ : θ = [i < n] ((i : ℝ) • τ)) :
-- imply
  (θ[j] - θ[i]).rotaryOn u v =
    θ[(⟨(j - i : ℤ).natAbs, by grind⟩ : Fin n)].rotaryOn u v ^ (j - i : ℤ).sign := by
-- proof
  have hθ' : ∀ k : Fin n, θ[k] = (k : ℝ) • τ := by
    intro k
    rw [hθ]
    rfl
  obtain hlt | heq | hgt := lt_trichotomy j i
  ·
    have hidx : (⟨(j - i : ℤ).natAbs, by grind⟩ : Fin n) = i - j :=
      Eq_Sub.Le (le_of_lt hlt)
    rw [SignSub.eq.Neg1.Lt hlt, hidx]
    have hinv_pow : θ[i - j].rotaryOn u v ^ (-1 : ℤ) = (θ[i - j].rotaryOn u v)⁻¹ := by
      change Matrix.signPow _ (-1) = _
      simp [Matrix.signPow]
    rw [hinv_pow]
    have hs : ((j : ℝ) - (i : ℝ)) = -((i - j : Fin n) : ℝ) := by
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
    rw [EqSignSub.Eq heq]
    change _ = 1
    rw [heq, sub_self, hzero]
  ·
    have hidx : (⟨(j - i : ℤ).natAbs, by grind⟩ : Fin n) = j - i :=
      Eq_Sub.Ge (le_of_lt hgt)
    rw [EqSignSub.Gt hgt, hidx]
    have hone_pow : θ[j - i].rotaryOn u v ^ (1 : ℤ) = θ[j - i].rotaryOn u v := by
      change Matrix.signPow _ 1 = _
      simp [Matrix.signPow]
    rw [hone_pow]
    congr 1
    simp only [hθ', ← sub_smul]
    rw [ValSub.eq.SubValS.of.Ge (le_of_lt hgt),
      CoeSub.eq.SubCoeS.of.Ge (Z := ℝ) (le_of_lt hgt)]


-- created on 2026-11-28
-- updated on 2026-12-21
