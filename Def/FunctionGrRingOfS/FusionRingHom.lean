module
public import Def.v1.Atlas.TensorCategories.code.GrothendieckRing.Part3
@[expose] public section


/-- The ring homomorphism between Grothendieck rings induced by a homomorphism of
fusion rings. -/
def grothendieckRing_induced_hom
    {ι : Type*} [DecidableEq ι] [Fintype ι]
    {κ : Type*} [DecidableEq κ] [Fintype κ]
    {R : FusionRing ι} {S : FusionRing κ}
    (φ : FusionRing.FusionRingHom R S) :
    FusionRing.GrRingOf R →+* FusionRing.GrRingOf S :=
  φ.inducedRingHom
