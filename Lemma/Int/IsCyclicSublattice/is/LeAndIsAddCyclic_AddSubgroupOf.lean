module
public import Initialize.Tactic.Attr.Basic
public import Def.GroupTheory.CyclicSublattice
open AddSubgroup


/--
[isCyclicSublattice_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/CyclicSublattice.lean)
-/
@[path]
private lemma main
  [AddCommGroup A]
  {L' L : AddSubgroup A} :
-- imply
  IsCyclicSublattice L' L ↔
      L' ≤ L ∧ IsAddCyclic (L ⧸ L'.addSubgroupOf L) :=
-- proof
  Iff.rfl

/--
[IsCyclicSublattice.le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/CyclicSublattice.lean)
-/
@[path]
private lemma le
  [AddCommGroup A]
  {L' L : AddSubgroup A}
-- given
  (h : IsCyclicSublattice L' L) :
-- imply
  L' ≤ L :=
-- proof
  h.1

/--
[IsCyclicSublattice.isAddCyclic_quotient](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/CyclicSublattice.lean)
-/
@[path]
private lemma isAddCyclic_quotient
  [AddCommGroup A]
  {L' L : AddSubgroup A}
-- given
  (h : IsCyclicSublattice L' L) :
-- imply
  IsAddCyclic (L ⧸ L'.addSubgroupOf L) :=
-- proof
  h.2

/--
[IsCyclicSublattice.mk](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/CyclicSublattice.lean)
-/
@[path]
private lemma mk
  [AddCommGroup A]
  {L' L : AddSubgroup A}
-- given
  (hle : L' ≤ L)
  (hcyc : IsAddCyclic (L ⧸ L'.addSubgroupOf L)) :
-- imply
  IsCyclicSublattice L' L :=
-- proof
  ⟨hle, hcyc⟩


-- created on 2026-10-20
-- updated on 2026-12-12
