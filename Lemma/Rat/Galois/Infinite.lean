import Mathlib
import Initialize.Tactic.Attr.Basic


/--
[topologicalClosure_eq_fixingSubgroup_fixedField](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/FieldTheory/Galois/Infinite.lean)
-/
@[path]
private lemma topologicalClosure_eq_fixingSubgroup_fixedField
  [Field k] [Field K] [Algebra k K] [IsGalois k K]
  {H : Subgroup Gal(K/k)} :
-- imply
  H.topologicalClosure = (IntermediateField.fixedField H).fixingSubgroup := by
-- proof
  sorry


-- created on 2026-10-20
-- updated on 2026-11-13
