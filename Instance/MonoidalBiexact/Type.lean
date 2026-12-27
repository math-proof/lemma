module
public import Theorem.v1.Atlas.TensorCategories.code.UnitSemisimplicity.MonoidalBiexact.Part3
@[expose] public section
open CategoryTheory MonoidalCategory Category CategoryTheory.Limits


namespace TensorCategories

/-- Any abelian rigid monoidal preadditive braided category is monoidally biexact.
The proof uses duality adjunctions to deduce that left/right tensoring preserves
monomorphisms and epimorphisms, and combines this with the nondegeneracy lemma above. -/
noncomputable instance monoidalBiexact_of_rigidCategory
    (C : Type u) [Category.{v} C] [MonoidalCategory C] [Abelian C]
    [MonoidalPreadditive C] [RigidCategory C] [BraidedCategory C] : MonoidalBiexact C where
  whiskerRight_mono := fun {X Y} f _inst Z => by
    have adj := tensorRightAdjunction (HasLeftDual.leftDual Z) Z
    haveI := adj.rightAdjoint_preservesLimits
    haveI : (tensorRight Z).PreservesMonomorphisms :=
      preservesMonomorphisms_of_preservesLimitsOfShape _
    exact (tensorRight Z).map_mono f
  whiskerLeft_mono := fun Z {X Y} f _inst => by
    have adj := tensorLeftAdjunction Z (HasRightDual.rightDual Z)
    haveI := adj.rightAdjoint_preservesLimits
    haveI : (tensorLeft Z).PreservesMonomorphisms :=
      preservesMonomorphisms_of_preservesLimitsOfShape _
    exact (tensorLeft Z).map_mono f
  whiskerRight_epi := fun {X Y} f _inst Z => by
    have adj := tensorRightAdjunction Z (HasRightDual.rightDual Z)
    haveI := adj.leftAdjoint_preservesColimits
    haveI : (tensorRight Z).PreservesEpimorphisms :=
      preservesEpimorphisms_of_preservesColimitsOfShape _
    exact (tensorRight Z).map_epi f
  whiskerLeft_epi := fun Z {X Y} f _inst => by
    have adj := tensorLeftAdjunction (HasLeftDual.leftDual Z) Z
    haveI := adj.leftAdjoint_preservesColimits
    haveI : (tensorLeft Z).PreservesEpimorphisms :=
      preservesEpimorphisms_of_preservesColimitsOfShape _
    exact (tensorLeft Z).map_epi f
  isZero_of_tensorObj_self_isZero := isZero_of_tensorSelf_isZero

end TensorCategories
