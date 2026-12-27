module
public import Theorem.v1.Atlas.TensorCategories.code.UnitSemisimplicity.MonoidalBiexact
@[expose] public section
open CategoryTheory MonoidalCategory Category CategoryTheory.Limits


namespace TensorCategories

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]

/-- In a preadditive monoidal category, the endomorphism ring of the unit object is
commutative; this upgrades the ring structure on `End(𝟙_ C)` to a `CommRing`. -/
instance endUnit_commRing : CommRing (End (𝟙_ C)) :=
  { (inferInstance : Ring (End (𝟙_ C))) with
    mul_comm := fun f g => by
      ext
      simp only [End.mul_asHom]
      exact endUnit_comm g.asHom f.asHom }

end

end TensorCategories
