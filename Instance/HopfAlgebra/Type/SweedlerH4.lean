module
public import Theorem.v1.Atlas.TensorCategories.code.SweedlerHopfInstance.Part7
@[expose] public section


namespace SweedlerH4

section

variable {k : Type*} [Field k]

/-- The full `k`-Hopf algebra structure on `SweedlerH4 k`, verifying both antipode axioms
on the basis. -/
noncomputable instance : HopfAlgebra k (SweedlerH4 k) where
  mul_antipode_rTensor_comul := by
    apply linearMap_ext_basis; intro i
    simp only [LinearMap.comp_apply, comul_is, antipode_is, counit_is]
    fin_cases i <;>
      simp [map_add, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
        e_zero_eq_one, e1_mul_e1, e1_mul_e2, e1_mul_e3,
        e2_mul_e1, e3_mul_e1, e3_mul_e2, neg_mul, mul_neg,
        Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
        add_comm, neg_add_cancel, add_neg_cancel]
  mul_antipode_lTensor_comul := by
    apply linearMap_ext_basis; intro i
    simp only [LinearMap.comp_apply, comul_is, antipode_is, counit_is]
    fin_cases i <;>
      simp [map_add, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
        e_zero_eq_one, e1_mul_e1, e1_mul_e2, e1_mul_e3,
        e2_mul_e1, e3_mul_e1, e3_mul_e2, neg_mul, mul_neg,
        Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
        add_comm, neg_add_cancel, add_neg_cancel]

end

end SweedlerH4
