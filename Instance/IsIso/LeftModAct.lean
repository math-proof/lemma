module
public import Theorem.v1.Atlas.TensorCategories.code.DualCategory.Part7
@[expose] public section


namespace CategoryTheory.DualCatObj

section

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]
variable (M : Type u) [Category.{v} M] [LeftModuleCategory C M]
variable {C M}

open Category MonoidalCategory LeftModCat Limits in
/-- Left whiskering preserves isomorphisms: if `f : A ⟶ B` is an isomorphism in `M` then
so is `X ◁ᵐ f`. -/
instance actWhiskerLeft_isIso (X : C) {A B : M} (f : A ⟶ B) [IsIso f] :
    IsIso (X ◁ᵐ f) where
  out := ⟨X ◁ᵐ inv f, by
    constructor
    · rw [← actWhiskerLeft_comp, IsIso.hom_inv_id,
          LeftModuleCategory.actWhiskerLeft_id]
    · rw [← actWhiskerLeft_comp, IsIso.inv_hom_id,
          LeftModuleCategory.actWhiskerLeft_id]⟩

end

end CategoryTheory.DualCatObj
