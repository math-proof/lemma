module
public import Def.v1.Atlas.TensorCategories.code.BasedRings.Part5
@[expose] public section


namespace FusionRing

section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : FusionRing ι)

/-- The inner automorphism subgroup is normal in `MulAut G`. -/
instance innerAutNormal (G : Type*) [Group G] : (InnerAutSubgroup G).Normal where
  conj_mem := by
    rintro φ ⟨g, rfl⟩ ψ
    refine ⟨ψ g, ?_⟩
    ext x
    simp only [innerAut, MulEquiv.coe_mk, Equiv.coe_fn_mk, MulAut.mul_apply]
    simp only [map_mul, map_inv, MulAut.apply_inv_self]

end

end FusionRing
