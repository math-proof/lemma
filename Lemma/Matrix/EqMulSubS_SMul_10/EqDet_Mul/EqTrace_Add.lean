import Initialize.Tactic.Attr.Basic
import Syntax.LinearAlgebra.Matrix.Pow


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

/--
[Matrix_sub_smul_one_mul_sub_smul_one_eq_zero](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_Matrix_sub_smul_one_mul_sub_smul_one_eq_zero.lean)
-/
@[path]
private lemma main
  [CommRing A]
  {M : A ^ [2, 2]}
  {a b : A}
-- given
  (h₀ : M.trace = a + b)
  (h₁ : M.det = a * b) :
-- imply
  (M - a • (1 : A ^ [2, 2])) * (M - b • (1 : A ^ [2, 2])) = 0 := by
-- proof
  have h := w2aux_mul_self_eq M
  rw [h₀, h₁] at h
  have e1 : M * b • (1 : A ^ [2, 2]) = b • M := by rw [mul_smul_comm, mul_one]
  have e2 : a • (1 : A ^ [2, 2]) * M = a • M := by rw [smul_mul_assoc, one_mul]
  have e3 : a • (1 : A ^ [2, 2]) * b • (1 : A ^ [2, 2]) =
      (a * b) • (1 : A ^ [2, 2]) := by
    rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
  rw [sub_mul, mul_sub, mul_sub, h, e1, e2, e3, add_smul]
  abel


-- created on 2026-10-05
-- updated on 2026-12-20
