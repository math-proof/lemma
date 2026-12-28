module
public import Def.v1.Atlas.TensorCategories.code.K0Bimodule
@[expose] public section


namespace FusionRing

section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : FusionRing ι)

/-- Right action of `Gr(R)ᵐᵒᵖ` on `K₀(R)` via `k0ActRight`. -/
instance instSMulRight : SMul (GrRingOf R)ᵐᵒᵖ (K0Group R) :=
  ⟨fun r m => ⟨R.k0ActRight m.coeff r.unop.coeff⟩⟩

end

end FusionRing
