module
public import Class.v1.Atlas.TensorCategories.code.DistinguishedInvertible
@[expose] public section
open CategoryTheory MonoidalCategory Category Limits TensorCategories


namespace CategoryTheory

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- Any pivotal category carries a `HasDistinguishedInvertibleData` instance whose
distinguished invertible object is the monoidal unit. -/
instance hasDistinguishedInvertibleDataOfPivotal
    (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
    [piv : PivotalCategory C] :
    HasDistinguishedInvertibleData C where
  distinguished := 𝟙_ C
  doubleDual_iso_tensor := fun P _ =>
    ⟨(piv.pivotalIso P).symm.trans (λ_ P).symm⟩
  doubleDual_self := ⟨(piv.pivotalIso (𝟙_ C)).symm⟩

end

end CategoryTheory
