module
public import Def.v1.Atlas.TensorCategories.code.FiniteTensorCategory.Part5
@[expose] public section


namespace CategoryTheory

/-- Definition 1.47.4 (EGNO): The regular object of a finite tensor category. -/
noncomputable abbrev Definition_1_47_4_RegularObject {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [h : HasRegularObject C] : FormalProjectiveSum h.fpData.I :=
  HasRegularObject.regularObj

end CategoryTheory
