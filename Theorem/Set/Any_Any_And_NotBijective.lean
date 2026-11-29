module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_3.Part2
public import Lemma.Set.One_to_one.is.All_RightarrowEqS
public import Lemma.Set.Eq.is.P
public import Lemma.Set.EqToFn
public import Lemma.Set.EqMk_fnFunction
open Chapter3 hiding Nat Set
open Chapter3.Function
open Set


public section

/--
[Function.bijective_incorrect_def](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private theorem main
  [SetTheory] :
-- imply
  ∃ X Y: Chapter3.Set, ∃ f: Function X Y, (∀ x: X, ∃! y: Y, y = f x) ∧ ¬ f.bijective :=
-- proof
  by
    use Chapter3.Nat, Chapter3.Nat
    set f := mk_fn fun x ↦ (0: Chapter3.Nat); use f
    constructor
    ·
      intros
      apply existsUnique_of_exists_of_unique
      ·
        use 0
        rw [Eq.is.P]
      intros; rw [Eq.is.P] at *; aesop
    rw [Function.bijective]
    suffices h : ¬ f.one_to_one by tauto
    rw [One_to_one.is.All_RightarrowEqS]
    push_neg; use 0, 1; simp [f, EqToFn, EqMk_fnFunction]


-- created on 2026-10-22
-- updated on 2026-10-26
