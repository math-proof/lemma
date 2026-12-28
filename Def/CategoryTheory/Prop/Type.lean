module
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Simple
@[expose] public section


namespace CategoryTheory

open Category MonoidalCategory MonObj Limits in
/-- An algebra object `A ∈ C` is semisimple when its category of modules is
preadditive and every module decomposes as a biproduct of simple modules. -/
def IsSemisimpleAlgebra.{v, u} {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (A : C) [MonObj A] : Prop :=
  ∃ (hp : Preadditive (Mod C A)),
    let hz : HasZeroMorphisms (Mod C A) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hp
    ∀ (X : Mod C A), ∃ (n : ℕ) (Y : Fin n → Mod C A)
      (_ : ∀ i, @Simple (Mod C A) _ hz (Y i))
      (_ : @HasBiproduct (Fin n) (Mod C A) _ hz Y),
      Nonempty (X ≅ @biproduct (Fin n) (Mod C A) _ hz Y _)

end CategoryTheory

open CategoryTheory Category MonoidalCategory MonObj Limits in
/-- An algebra object `A ∈ C` is simple when its category of modules has a unique
simple object up to isomorphism. -/
def CategoryTheory.IsSimpleAlgebra {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (A : C) [MonObj A] : Prop :=
  ∃ (hz : HasZeroMorphisms (Mod C A)) (S : Mod C A) (_ : @Simple (Mod C A) _ hz S),
    ∀ (X : Mod C A), @Simple (Mod C A) _ hz X → Nonempty (X ≅ S)
