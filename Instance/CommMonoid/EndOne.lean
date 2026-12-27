module
public import Theorem.v1.Atlas.TensorCategories.code.UnitSemisimplicity.MonoidalBiexact
@[expose] public section
open CategoryTheory MonoidalCategory Category CategoryTheory.Limits


namespace TensorCategories

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The monoid `End(𝟙_ C)` of endomorphisms of the unit object of a monoidal category is
commutative, packaged as a `CommMonoid` instance (Proposition 1.2.7). -/
instance endUnit_commMonoid : CommMonoid (End (𝟙_ C)) where
  mul_comm f g := by
    ext
    simp only [End.mul_asHom]
    exact endUnit_comm g.asHom f.asHom

end

end TensorCategories
