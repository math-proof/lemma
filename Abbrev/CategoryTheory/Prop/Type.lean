module
public import Def.v1.Atlas.TensorCategories.code.AlgebrasInCategoriesDefsBatch
public import Def.v1.Atlas.TensorCategories.code.AlgebrasInCategoriesDefs
@[expose] public section


namespace CategoryTheory

/-- Top-level abbreviation for Definition 2.9.21: an algebra `A` in `C` is exact iff the
module category `Mod_C(A)` is exact. -/
abbrev Definition_2_9_21 {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A] [LeftModuleCategory C (Mod C A)] : Prop := Definition_2_9_21_ExactAlgebra A

/-- An algebra `A` in `C` is exact if its category of right modules is exact.
Originally named `Definition_2_9_21_ExactAlgebra` in this source. -/
abbrev Definition_2_9_21_ExactRightAlgebra {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (A : C) [MonObj A]
    [LeftModuleCategory C (RightMod_ (A := A))] : Prop :=
  IsExactAlgebra A

end CategoryTheory
