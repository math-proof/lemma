module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_3.Part2
public import Lemma.Set.EqMk_fnFunction
public import Lemma.Set.Eq.is.All_Eq
open Chapter3.SetTheory Chapter3.SetTheory.Set Set
public section


/--
[Chapter3.SetTheory.Set.f_circ_g_3_3_14](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  :
-- imply
  f_3_3_14 ○ g_3_3_14 = Function.mk_fn (fun x ↦ ((2*(x:ℕ)+6:ℕ):Nat)) := by
-- proof
    simp [Eq.is.All_Eq, EqMk_fnFunction]
    intros; ring


-- created on 2026-10-22
-- updated on 2026-11-30
