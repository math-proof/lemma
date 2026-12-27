module
public import Def.v1.Atlas.TensorCategories.code.ConcreteModuleCategories.Part2
@[expose] public section


namespace CategoryTheory

open Category MonoidalCategory LeftModCat in
/-- Any monoidal category `C` is a `(C, C)`-bimodule category over itself, with all coherence
axioms reduced to the pentagon and triangle identities. -/
instance selfBimoduleCategoryInstance
    (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] :
    BimoduleCategory C C C where
  __ := selfBimoduleCategoryStruct C
  left_pentagon X Y Z N := by
    simp only [selfBimoduleCategoryStruct]
    exact pentagon X Y Z N
  right_pentagon N X Y Z := by
    simp only [selfBimoduleCategoryStruct]
    exact pentagon N X Y Z
  middle_assoc X Y N Z := by
    simp only [selfBimoduleCategoryStruct]
    exact pentagon X Y N Z
  left_unit X N := by
    simp only [selfBimoduleCategoryStruct]
    exact triangle X N
  right_unit N Y := by
    simp only [selfBimoduleCategoryStruct]
    exact triangle N Y
  right_middle_pentagon X N Y Z := by
    simp only [selfBimoduleCategoryStruct]
    exact pentagon X N Y Z

end CategoryTheory
