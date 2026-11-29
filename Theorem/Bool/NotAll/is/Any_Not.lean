module

public import Initialize.Tactic.Attr.Basic

public import Theorem.Bool.Any.is.NotAll_Not

public section

open Bool


/--
attribute generated:
- [path](?lemma=Bool.NotAll.is.Any_Not)
- [comm](?lemma=Bool.NotAll.is.Any_Not)
-/
@[comm]
public theorem Bool.NotAll.is.Any_Not
-- given
  (p : α → Prop) :
-- imply
  (¬∀ x : α, p x) ↔ ∃ x : α, ¬p x := by
-- proof
  rw [Any.is.NotAll_Not]
  simp


-- created on 2024-07-01
