import Lemma.Matrix.MulVecRotary'.eq.Stack_IteEqMod_20_AddMulSGet
import Lemma.Matrix.Rotary'Neg.eq.TRotary'
import Mathlib
import Def.FunctionFin_Real.Matrix_Fin_Real
import Def.Fin.FinAdd
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
open Fin Matrix
open scoped Matrix
set_option maxHeartbeats 500000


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
    [j < d + d]
      if hj : (j : ℕ) % 2 = 0 then
        x[j] * θ.cos ⟨(j : ℕ) / 2, by omega⟩ +
          x[(⟨(j : ℕ) + 1, by omega⟩ : Fin (d + d))] *
            θ.sin ⟨(j : ℕ) / 2, by omega⟩
      else
        x[j] * θ.cos ⟨(j : ℕ) / 2, by omega⟩ -
          x[(⟨(j : ℕ) - 1, by omega⟩ : Fin (d + d))] *
            θ.sin ⟨(j : ℕ) / 2, by omega⟩ := by
-- proof
  rw [← Rotary'Neg.eq.TRotary', MulVecRotary'.eq.Stack_IteEqMod_20_AddMulSGet]
  funext j
  rw [neg_cos, neg_sin]
  if hj : (j : ℕ) % 2 = 0 then
    simp only [dite_eq_left hj, Pi.neg_apply]
    ring
  else
    simp only [dite_eq_right hj, Pi.neg_apply]
    ring


-- created on 2023-06-03
-- updated on 2026-12-11
