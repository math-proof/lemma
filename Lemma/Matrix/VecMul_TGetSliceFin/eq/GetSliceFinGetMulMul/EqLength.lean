import Lemma.Matrix.VecMul_TGetSliceFin.eq.GetSliceFinGetMulMul
import Instance.CoeDep.FunctionFin.Type.FunctionFin
open Matrix
open scoped Matrix


@[path]
private lemma main
  {n d m : ℕ}
  {s : Slice}
-- given
  (Q K : ℝ ^ (n × d))
  (W : ℝ ^ (d × d))
  (r : Fin n)
  (h : s.length n = m) :
-- imply
  have : Fact (s.length n = m) := ⟨h⟩
  (Q[r] ᵥ* W ᵥ* ((K : Fin n → Fin d → ℝ).getSliceFin s : Fin m → Fin d → ℝ)ᵀ : Fin m → ℝ) =
    ((Q * W * Kᵀ)[r].getSliceFin s : Fin m → ℝ) := by
-- proof
  subst m
  simpa using VecMul_TGetSliceFin.eq.GetSliceFinGetMulMul Q K W r s


-- created on 2026-12-21
