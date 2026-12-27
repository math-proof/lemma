module
public import Theorem.v1.Atlas.TensorCategories.code.SweedlerConcrete.Part4
public import Theorem.Category.Atlas.v1.TensorCategories.code.SweedlerConcrete
public import Def.v1.Atlas.TensorCategories.code.HopfAlgebraExamples.Part2
public import Theorem.v1.Atlas.TensorCategories.code.SweedlerHopfInstance.Part6
set_option linter.unusedSimpArgs false
open Coalgebra HopfAlgebra
open scoped TensorProduct


public section

variable {k : Type*} [Field k]

namespace SweedlerH4

/-- `e 2 * e 2 = 0` on the Sweedler basis. -/
lemma e2_mul_e2_aux : (e 2 : SweedlerH4 k) * e 2 = 0 := by
  ext m
  simp only [coeff_mul, coeff_e, coeff_zero', Fin4_sum, basisMul]
  fin_cases m <;> simp

lemma e2_mul_e3_aux : (e 2 : SweedlerH4 k) * e 3 = 0 := by
  ext m; simp only [coeff_mul, coeff_e, coeff_zero', Fin4_sum, basisMul]; fin_cases m <;> simp

lemma e3_mul_e3_aux : (e 3 : SweedlerH4 k) * e 3 = 0 := by
  ext m; simp only [coeff_mul, coeff_e, coeff_zero', Fin4_sum, basisMul]; fin_cases m <;> simp

set_option maxHeartbeats 800000 in
lemma comulLM_mul_basis_aux {i j : Fin 4} :
    comulLM ((e i : SweedlerH4 k) * e j) = comulLM (e i) * comulLM (e j) := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.zero_eta, Fin.mk_one, comulLM_one, e_zero_eq_one, e0_mul, mul_e0, e1_mul_e1, e1_mul_e2, e1_mul_e3,
      e2_mul_e1, e2_mul_e2_aux, e2_mul_e3_aux, e3_mul_e1, e3_mul_e2, e3_mul_e3_aux,
      comulLM_e0, comulLM_e1, comulLM_e2, comulLM_e3, mul_add, add_mul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg, map_zero, map_neg, TensorProduct.add_tmul, TensorProduct.tmul_add,
      add_zero, zero_add, neg_add_cancel, add_neg_cancel, neg_zero, neg_neg,
      mul_one, one_mul] <;>
    try abel

set_option maxHeartbeats 800000 in
lemma counitLM_mul_basis_aux {i j : Fin 4} :
    counitLM ((e i : SweedlerH4 k) * e j) = counitLM (e i) * counitLM (e j) := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.zero_eta, Fin.mk_one, e_zero_eq_one, e0_mul, mul_e0, e1_mul_e1, e1_mul_e2,
      e1_mul_e3, e2_mul_e1, e2_mul_e2_aux, e2_mul_e3_aux, e3_mul_e1, e3_mul_e2, e3_mul_e3_aux,
      counitLM_e0, counitLM_e1, counitLM_e2, counitLM_e3, mul_one, one_mul]

lemma counitLM_mul_local (a b : SweedlerH4 k) :
    counitLM (a * b : SweedlerH4 k) = counitLM a * counitLM b := by
  conv_lhs => rw [eq_sum_basis a, eq_sum_basis b]
  conv_rhs => rw [eq_sum_basis a, eq_sum_basis b]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, map_smul, smul_eq_mul,
    smul_mul_smul_comm]
  congr 1; ext i; congr 1; ext j
  simp only [counitLM_mul_basis_aux]; ring

set_option maxHeartbeats 800000 in
lemma comulLM_mul_local (a b : SweedlerH4 k) :
    comulLM (a * b : SweedlerH4 k) = comulLM a * comulLM b := by
  conv_lhs => rw [eq_sum_basis a, eq_sum_basis b]
  conv_rhs => rw [eq_sum_basis a, eq_sum_basis b]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, map_smul,
    smul_mul_smul_comm]
  congr 1; ext i; congr 1; ext j
  rw [comulLM_mul_basis_aux (k := k)]

end SweedlerH4
