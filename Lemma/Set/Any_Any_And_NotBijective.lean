module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_1_api
public import Theorem.Analysis.Tools.ExistsUnique.Part2
public import Notation.Analysis.Section_3_3
public import Abbrev.Set.FunctionNatS
public import Abbrev.Function.Prop
public import Abbrev.Chapter3.Type
public import Abbrev.Chapter3.FunctionFin3Brace_4
public import Abbrev.Chapter3.FunctionFin2Brace_34
public import Abbrev.Chapter3.FunctionFin3Brace_45
public import Abbrev.Function.Function.Subset
public import Abbrev.Function.Function.Set
public import Lemma.Set.One_to_one.is.All_RightarrowEqS
public import Lemma.Set.Eq.is.P
public import Lemma.Set.EqMk_fnFunction
open Chapter3.Function Set
public section


/--
[Function.bijective_incorrect_def](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory] :
-- imply
  ∃ X Y: Chapter3.Set, ∃ f: Chapter3.Function X Y, (∀ x: X, ∃! y: Y, y = f x) ∧ ¬ f.bijective := by
-- proof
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
    rw [Chapter3.Function.bijective]
    suffices h : ¬ f.one_to_one by tauto
    rw [One_to_one.is.All_RightarrowEqS]
    push Not; use 0, 1; simp [f, EqMk_fnFunction]


-- created on 2026-10-22
-- updated on 2026-11-30
