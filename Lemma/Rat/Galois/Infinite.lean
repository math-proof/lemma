import Mathlib
import Initialize.Tactic.Attr.Basic
open InfiniteGalois


/--
[topologicalClosure_eq_fixingSubgroup_fixedField](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/FieldTheory/Galois/Infinite.lean)
-/
@[path]
private lemma main
  [Field k] [Field K] [Algebra k K] [IsGalois k K]
  {H : Subgroup Gal(K/k)} :
-- imply
  H.topologicalClosure = (IntermediateField.fixedField H).fixingSubgroup := by
-- proof
  apply le_antisymm
  ·
    exact H.topologicalClosure_minimal
      ((IntermediateField.le_iff_le _ _).mp le_rfl) (fixingSubgroup_isClosed _)
  ·
    have hmono : H ≤ H.topologicalClosure := H.le_topologicalClosure
    have hfix : IntermediateField.fixedField H.topologicalClosure ≤
      IntermediateField.fixedField H :=
      IntermediateField.fixedField_le hmono
    have hle : (IntermediateField.fixedField H).fixingSubgroup ≤
      (IntermediateField.fixedField H.topologicalClosure).fixingSubgroup :=
      IntermediateField.fixingSubgroup_le hfix
    rwa [fixingSubgroup_fixedField
      ⟨H.topologicalClosure, H.isClosed_topologicalClosure⟩] at hle


-- created on 2026-10-20
-- updated on 2027-01-01
