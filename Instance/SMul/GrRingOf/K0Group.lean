module
public import Def.v1.Atlas.TensorCategories.code.K0Bimodule
@[expose] public section


namespace FusionRing

section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : FusionRing ι)

/-- Left action of the Grothendieck ring `Gr(R)` on `K₀(R)` via `k0ActLeft`. -/
instance instSMulLeft : SMul (GrRingOf R) (K0Group R) :=
  ⟨fun r m => ⟨R.k0ActLeft r.coeff m.coeff⟩⟩

end

end FusionRing
