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
public import Class.v1.Atlas.TensorCategories.code.ExactModuleCategory
@[expose] public section


namespace CategoryTheory.ExactModuleCategory

universe v₁ v₂ v₃ u₁ u₂ u₃
open Category MonoidalCategory LeftModCat Limits
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {M : Type u₂} [Category.{v₂} M] [ExactModuleCategory C M]
/-- In the finite abelian setting, whiskering an epi on the right by an object of the
module category yields an epi. -/
class QuasiFrobeniusProperty (A : Type*) [Category A] : Prop where
  projective_is_injective : ∀ (X : A), [Projective X] → Injective X
  injective_is_projective : ∀ (X : A), [Injective X] → Projective X

end CategoryTheory.ExactModuleCategory
