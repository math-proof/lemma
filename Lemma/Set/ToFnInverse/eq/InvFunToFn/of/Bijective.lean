module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_3_inv
public import Lemma.Set.Eq_Inverse.is.Eq.of.Bijective
public import Lemma.Set.Bijective.is.BijectiveToFn
open Chapter3.Function Set
public section


/--
[Function.inverse_eq](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {X Y: Chapter3.Set} [Nonempty X]
  {f: Chapter3.Function X Y}
-- given
  (h: f.bijective) :
-- imply
  (f.inverse h).to_fn = Function.invFun f.to_fn := by
-- proof
    ext y; congr; symm
    rw [Eq_Inverse.is.Eq.of.Bijective]
    apply Function.rightInverse_invFun ((Bijective.is.BijectiveToFn (f := f)).mp h).2


-- created on 2026-10-22
-- updated on 2026-11-30
