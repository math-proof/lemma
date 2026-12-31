import Mathlib
import Initialize.Tactic.Attr.Basic
import Abbrev.Analysis.Section_3_1_api
import Abbrev.Analysis.Section_3_2_api
import Theorem.Analysis.Section_3_4.Part8
import Theorem.Analysis.Section_3_5.Part11
import Abbrev.Set.Set.Function
open Chapter3.SetTheory.Set hiding Fin
open Chapter3 hiding Nat Set
open Chapter3.SetTheory
open Chapter3.SetTheory.Set.Fin


/--
[SetTheory.Set.Fin.toNat_spec](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_5.lean)
-/
@[path]
private lemma main
  [SetTheory]
  {n:ℕ}
  {i: Chapter3.SetTheory.Set.Fin n} :
-- imply
  ∃ h : i < n, i = Fin_mk n i h :=
-- proof
  Chapter3.SetTheory.Set.Fin.toNat_spec i


-- created on 2026-10-22
