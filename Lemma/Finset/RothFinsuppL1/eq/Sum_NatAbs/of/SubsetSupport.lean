module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary
open MathlibExt.NumberTheory.RothAuxiliary
public section


@[path]
private lemma main
  {f : Finsupp α ℤ}
  {s : Finset α}
-- given
  (hfs : f.support ⊆ s) :
-- imply
  rothFinsuppL1 f = ∑ a ∈ s, (f a).natAbs := by
-- proof
  unfold rothFinsuppL1
  apply Finset.sum_subset hfs
  intro a ha hnot
  rw [Finsupp.notMem_support_iff.mp hnot]
  simp


-- created on 2026-10-21
-- updated on 2026-11-29
