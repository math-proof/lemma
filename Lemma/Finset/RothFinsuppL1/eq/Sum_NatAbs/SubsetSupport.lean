module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.RothAuxiliary
open MathlibExt.NumberTheory.RothAuxiliary


@[path]
private lemma main
  {f : Finsupp α ℤ}
  {s : Finset α}
-- given
  (h₀ : f.support ⊆ s) :
-- imply
  rothFinsuppL1 f = ∑ a ∈ s, (f a).natAbs := by
-- proof
  unfold rothFinsuppL1
  apply Finset.sum_subset h₀
  intro a ha h₁
  rw [Finsupp.notMem_support_iff.mp h₁]
  simp


-- created on 2026-10-21
-- updated on 2026-12-30
