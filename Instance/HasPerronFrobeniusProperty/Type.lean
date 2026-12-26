module
public import Def.v1.Atlas.TensorCategories.code.FrobeniusPerron.Part4
public import Theorem.v1.Atlas.TensorCategories.code.FrobeniusPerron.Part4
@[expose] public section


namespace FusionRing

section

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- General `HasPerronFrobeniusProperty` instance combining the existence
result `perronFrobeniusExistence` with the uniqueness
`PerronFrobeniusGeneral.pfUnique_general`. -/
noncomputable instance instHasPerronFrobeniusPropertyGeneral
    (ι : Type*) [DecidableEq ι] [Fintype ι] [Nonempty ι] :
    FusionRing.HasPerronFrobeniusProperty ι where
  pfEigenvec := fun M hM => perronFrobeniusExistence M hM
  pfUnique := fun M hM r₁ r₂ v w hv hev hw hew =>
    PerronFrobeniusGeneral.pfUnique_general M hM r₁ r₂ v w hv hev hw hew

end

end FusionRing
