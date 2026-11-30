module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_2
public section


/--
[Russells_paradox](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_2.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory] :
-- imply
  ¬ Chapter3.axiom_of_universal_specification := by
-- proof
    intro h
    set P : Chapter3.Object → Prop := fun x ↦ ∃ X:Chapter3.Set, x = X ∧ x ∉ X
    choose Ω hΩ using h P
    if h : (Ω:Chapter3.Object) ∈ Ω then
      have : P (Ω:Chapter3.Object) := (hΩ _).mp h
      obtain ⟨Ω', ⟨hΩ1, hΩ2⟩⟩ := this
      simp at hΩ1
      rw [←hΩ1] at hΩ2
      contradiction
    else
      have : P (Ω:Chapter3.Object) := by use Ω
      rw [←hΩ] at this
      contradiction


-- created on 2026-10-22
-- updated on 2026-11-30
