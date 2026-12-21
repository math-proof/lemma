import Def.Data.Vector.Basic
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Syntax.LinearAlgebra.Matrix.Pow
open Matrix
open scoped Matrix


@[path]
private lemma main
  {n d : ℕ}
-- given
  (Q K : ℝ ^ [n, d])
  (W : ℝ ^ [d, d])
  (r : Fin n)
  (s : Slice) :
-- imply
  Q[r] ᵥ* W ᵥ* ((K : Fin n → Fin d → ℝ).getSliceFin s)ᵀ =
    (Q * W * Kᵀ)[r].getSliceFin s := by
-- proof
  funext j
  dsimp [GetElem.getElem, Function.getSliceFin, Matrix.vecMul, dotProduct]
  have ht (a : Fin d) :
    (((K : Fin n → Fin d → ℝ).getSliceFin s)ᵀ) a j =
    ((K : Fin n → Fin d → ℝ).getSliceFin s) j a :=
    rfl
  conv_lhs =>
    arg 2
    intro i_1
    arg 2
    rw [ht]
  dsimp [Function.getSliceFin]
  erw [Matrix.mul_apply_eq_vecMul]
  dsimp [Matrix.vecMul, dotProduct]
  conv_rhs =>
    arg 2
    intro i_1
    arg 1
    erw [Matrix.mul_apply]


-- created on 2026-12-21
