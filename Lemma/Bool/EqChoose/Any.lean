import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Tools.ExistsUnique


/--
[choose_eq](https://github.com/teorth/analysis/blob/main/Analysis/Tools/ExistsUnique.lean)
-/
@[path]
private lemma main
  {p: α → Prop}
  {x : α}
-- given
  (h : ∃! x, p x)
  (h₀ : p x) :
-- imply
  h.choose = x :=
-- proof
  ExistsUnique.choose_eq h h₀


-- created on 2026-10-20
-- updated on 2027-01-01
