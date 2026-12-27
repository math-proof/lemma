import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Misc.erdos_613.Part2
open Classical
open scoped BigOperators
open PikhurkoN5.V PikhurkoN5 PikhurkoN5.Finset


/--
[exists_subset_card_eq](https://github.com/teorth/analysis/blob/main/Analysis/Misc/erdos_613.lean)
-/
@[path]
private lemma main
  {s : Finset α}
  {k : ℕ}
-- given
  (h : k ≤ s.card) :
-- imply
  ∃ t ⊆ s, t.card = k :=
-- proof
  PikhurkoN5.Finset.exists_subset_card_eq s h


-- created on 2026-10-22
-- updated on 2026-12-26
