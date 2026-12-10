import Lemma.Matrix.MulRotary'.eq.Fun_IteEqModular_20SubMulS__AddMulSGet
import Lemma.Matrix.Rotary'Neg.eq.TRotary'
import Mathlib
import Def.FunctionFin_Real.Matrix_Fin_Real
import Def.Fin.FinAdd
open Fin Matrix
open scoped Matrix
set_option maxHeartbeats 500000


private lemma div_two_lt
  {d : ℕ}
-- given
  (j : Fin (d + d)) :
-- imply
  (j : ℕ) / 2 < d := by
-- proof
  have hj := j.isLt
  omega

private lemma neg_cos
  {d : ℕ}
-- given
  (θ : Fin d → ℝ) :
-- imply
  (-θ).cos = θ.cos := by
-- proof
  funext i
  simp [Function.cos, Cos.cos, Pi.neg_apply, Real.cos_neg]

private lemma neg_sin
  {d : ℕ}
-- given
  (θ : Fin d → ℝ) :
-- imply
  (-θ).sin = -θ.sin := by
-- proof
  funext i
  simp [Function.sin, Sin.sin, Pi.neg_apply, Real.sin_neg]

/--
Interleaved rotation transposed, applied to a vector, entrywise: the transpose
swaps the roles of `sin` and its sign relative to `θ.rotary' *ᵥ x`.
-/
@[path]
private lemma main
  {d : ℕ}
-- given
  (θ : Fin d → ℝ)
  (x : Fin (d + d) → ℝ) :
-- imply
  (θ.rotary')ᵀ *ᵥ x =
    fun j : Fin (d + d) =>
      if (j : ℕ) % 2 = 0 then
        x[j] * θ.cos ⟨(j : ℕ) / 2, div_two_lt j⟩ +
          x[Fin.stepOdd ⟨(j : ℕ) / 2, div_two_lt j⟩] * θ.sin ⟨(j : ℕ) / 2, div_two_lt j⟩
      else
        x[j] * θ.cos ⟨(j : ℕ) / 2, div_two_lt j⟩ -
          x[Fin.stepEven ⟨(j : ℕ) / 2, div_two_lt j⟩] * θ.sin ⟨(j : ℕ) / 2, div_two_lt j⟩ := by
-- proof
  rw [← Rotary'Neg.eq.TRotary', MulRotary'.eq.Fun_IteEqModular_20SubMulS__AddMulSGet]
  funext j
  rw [neg_cos, neg_sin]
  if hj : (j : ℕ) % 2 = 0 then
    rw [ite_eq_left hj, ite_eq_left hj]
    simp only [Pi.neg_apply]
    ring
  else
    rw [ite_eq_right hj, ite_eq_right hj]
    simp only [Pi.neg_apply]
    ring


-- created on 2023-06-03
-- updated on 2026-12-10
