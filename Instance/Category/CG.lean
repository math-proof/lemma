module
public import Theorem.v1.Atlas.TensorCategories.code.GradedVec
@[expose] public section
open CategoryTheory


namespace CG

section

variable {G : Type u} [Monoid G] {A : Type v} [CommGroup A]
variable {ω : NormalizedGroupCocycle3 G A}

/-- Category instance on `CG G A ω`: composition multiplies the
underlying scalars and identity morphisms have scalar `1`. -/
instance instCategory : Category (CG G A ω) where
  Hom := CG.Hom
  id _ := ⟨1, rfl⟩
  comp f f' := ⟨f.val * f'.val, f.eq.trans f'.eq⟩
  id_comp _ := Hom.ext (one_mul _)
  comp_id _ := Hom.ext (mul_one _)
  assoc _ _ _ := Hom.ext (mul_assoc _ _ _)

end

end CG
