module
public import Mathlib.CategoryTheory.Monoidal.Category
public import Notation.v1.Atlas.TensorCategories.code.ModuleCategory
public import Abbrev.CategoryTheory.TypeMax.Definition_2_1_2
@[expose] public section


namespace CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃
open Category MonoidalCategory
open LeftModCat
/-- Definition 2.1.6 (EGNO): A predicate `P : M → Prop` defines a module subcategory of the
left module category `M` if it is closed under the action of `C`, i.e. `P N` implies
`P (X ⊗ᵐ N)` for every `X : C`. -/
class IsModuleSubcategory (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (M : Type u₂) [Category.{v₂} M] [LeftModuleCategoryStruct C M]
    (P : M → Prop) : Prop where
  closed_under_action : ∀ (X : C) (N : M), P N → P (X ⊗ᵐ N)

end CategoryTheory
