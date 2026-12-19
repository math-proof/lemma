import Initialize.Tactic.Attr.Basic
import Syntax.LinearAlgebra.Matrix.Pow


/--
[Matrix_det_eq_zero_of_isIdempotentElem_of_trace_eq_one](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_Matrix_det_eq_zero_of_isIdempotentElem_of_trace_eq_one.lean)
-/

private lemma w2aux_mul_self_eq
  [CommRing A]
-- given
  (M : A ^ [2, 2]) :
-- imply
  M * M = M.trace • M - M.det • (1 : A ^ [2, 2]) := by
-- proof
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne, ne_eq, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, not_false_eq_true,
    Fin.one_eq_zero_iff, mul_zero, mul_one]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
@[path]
private lemma main
  [CommRing A]
  {e : A ^ [2, 2]}
-- given
  (h₀ : IsIdempotentElem e)
  (h₁ : e.trace = 1) :
-- imply
  e.det = 0 := by
-- proof
  have hch := w2aux_mul_self_eq e
  rw [h₀.eq, h₁, one_smul] at hch
  have h0 : e.det • (1 : A ^ [2, 2]) = 0 := sub_eq_self.mp hch.symm
  have h00 := congrFun (congrFun h0 0) 0
  simpa using h00


-- created on 2026-10-05
