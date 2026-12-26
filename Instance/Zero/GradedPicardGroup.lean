module
public import Def.v1.Atlas.AlgebraicGeometryI.code.PicardProjective.Part4
@[expose] public section


namespace PicardProjective

/-- The zero element of the graded Picard group (additive notation): the class of
the trivial fraction. -/
noncomputable instance gradedPicardGroupZero (σ : Type*) (k : Type*) [Field k] :
    Zero (GradedPicardGroup σ k) :=
  ⟨⟦HomogFraction.one σ k⟧⟩

end PicardProjective
