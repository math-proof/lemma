module
public import Mathlib.CategoryTheory.Monoidal.Category
public import Structure.v1.Atlas.TensorCategories.code.ModuleCategory.Part2
public import Abbrev.CategoryTheory.TypeMax.Definition_2_2_1
public import Abbrev.v1.Atlas.TensorCategories.code.FiniteAbelianCategoryDef
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Noetherian
public import Mathlib.RingTheory.Finiteness.Defs
public import Def.v1.Atlas.TensorCategories.code.ExactModuleCategory.Part2
@[expose] public section


namespace CategoryTheory.ExactModuleCategory

universe v₁ v₂ v₃ u₁ u₂ u₃
open Category MonoidalCategory LeftModCat Limits
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {M : Type u₂} [Category.{v₂} M] [ExactModuleCategory C M]
/-- The class asserting that left whiskering by an object of `C` preserves monos and epis
in the module category `M`, i.e. the module action is biexact in its first argument. -/
class BiexactAction (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (M : Type u₂) [Category.{v₂} M] [ExactModuleCategory C M] [Abelian M] where
  actWhiskerLeft_preserves_mono :
    ∀ (L : C) {A B : M} (f : A ⟶ B) [Mono f], Mono (L ◁ᵐ f)
  actWhiskerLeft_preserves_epi :
    ∀ (L : C) {A B : M} (f : A ⟶ B) [Epi f], Epi (L ◁ᵐ f)

end CategoryTheory.ExactModuleCategory
