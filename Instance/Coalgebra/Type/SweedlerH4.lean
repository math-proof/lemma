module
public import Theorem.v1.Atlas.TensorCategories.code.SweedlerHopfInstance.Part6
@[expose] public section


namespace SweedlerH4

section

variable {k : Type*} [Field k]

/-- The full `k`-coalgebra structure on `SweedlerH4 k`, verifying coassociativity and the
counit axioms on the basis. -/
noncomputable instance : Coalgebra k (SweedlerH4 k) where
  coassoc := by
    apply linearMap_ext_basis; intro i
    simp only [LinearMap.comp_apply, comul_is]
    fin_cases i <;>
      simp [map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        TensorProduct.assoc_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
        add_assoc]
  rTensor_counit_comp_comul := by
    apply linearMap_ext_basis; intro i
    simp only [LinearMap.comp_apply, comul_is, counit_is]
    fin_cases i <;>
      simp [map_add, LinearMap.rTensor_tmul, TensorProduct.mk_apply]
  lTensor_counit_comp_comul := by
    apply linearMap_ext_basis; intro i
    simp only [LinearMap.comp_apply, comul_is, counit_is]
    fin_cases i <;>
      simp [map_add, LinearMap.lTensor_tmul,
        TensorProduct.mk_apply, LinearMap.flip_apply]

end

end SweedlerH4
