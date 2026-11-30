module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_3_1.Part5
public import Lemma.Nat.Nat.is.Eq
open Chapter3.SetTheory.Set Chapter3.SetTheory Nat
public section


/--
[Chapter3.SetTheory.Set.ofNat_inj](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {n m:ℕ} :
-- imply
  (OfNat.ofNat n : Chapter3.Nat) = (OfNat.ofNat m : Chapter3.Nat) ↔ OfNat.ofNat n = OfNat.ofNat m := by
-- proof
    convert Nat.is.Eq


-- created on 2026-10-22
-- updated on 2026-11-30
