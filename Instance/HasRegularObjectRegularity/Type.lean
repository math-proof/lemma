module
public import Theorem.v1.Atlas.TensorCategories.code.FiniteTensorCategory.Part4
@[expose] public section


namespace CategoryTheory

section

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [FiniteTensorCategory k C]
variable {C : Type u} [Category.{v} C]

/-- Any `HasRegularObject` automatically satisfies the regularity hypotheses. -/
instance (priority := 100) hasRegularObjectRegularity_of_hasRegularObject
    (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [h : HasRegularObject C] : HasRegularObjectRegularity C where
  regularCoeff_allPos := by
    intro i
    simpa [HasRegularObject.regularCoeff, HasRegularObject.regularObj,
      FiniteTensorCategoryFPData.regularObject_coeff] using h.fpData.fpDimSimple_pos i
  fpdimRegular_ne_zero := fpdimRegular_ne_zero_of_pos

end

end CategoryTheory
