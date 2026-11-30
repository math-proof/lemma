module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_3_fn
public import Lemma.Nat.F333aNat.eq.Add_1
open Chapter3.SetTheory Chapter3.SetTheory.Set Nat
public section


/--
[Chapter3.SetTheory.Set.f_3_3_3a_eval'''](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {n:ℕ} :
-- imply
  f_3_3_3a (2*n+3: ℕ) = (2*n+4:ℕ) := by
-- proof
    convert F333aNat.eq.Add_1


-- created on 2026-10-22
-- updated on 2026-11-30
