module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_2
public import Lemma.Set.All_Empty
public import Lemma.Set.Eq.of.All_In
open Chapter3.SetTheory Chapter3.SetTheory.Set
public section


/--
[SetTheory.Set.axiom_of_regularity](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_2.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {A:Chapter3.Set}
-- given
  (h: A ≠ ∅) :
-- imply
  ∃ x:A, ∀ S:Chapter3.Set, x.val = S → Disjoint S A := by
-- proof
    choose x hx hx' using regularity_axiom A (nonempty_def h)
    use ⟨x, hx⟩
    intro S hS
    specialize hx' S hS
    rw [disjoint_iff]
    apply _root_.Set.Eq.of.All_In
    intro z
    constructor
    ·
      intro hz
      exact False.elim (hx' ⟨z, ((Chapter3.SetTheory.Set.mem_inter z S A).mp hz).2, ((Chapter3.SetTheory.Set.mem_inter z S A).mp hz).1⟩)
    ·
      intro hz
      exact False.elim (_root_.Set.All_Empty z hz)


-- created on 2026-10-22
-- updated on 2026-11-30
