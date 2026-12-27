module
public import Mathlib.CategoryTheory.Monoidal.Mod_
@[expose] public section


namespace CategoryTheory

/-- Alias for `IsMod_Hom` matching the textbook numbering of Definition 2.9.6 in the
left-module setting, expressed via Mathlib's `ModObj` typeclass. -/
abbrev Definition_2_9_6_left {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A] {M N : C}
    [ModObj A M] [ModObj A N] (f : Quiver.Hom M N) : Prop :=
  IsModHom A f

end CategoryTheory
