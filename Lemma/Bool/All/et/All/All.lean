import Initialize.Tactic.Attr.Basic
import Syntax.Logic.Quantifier


@[path]
private lemma main
  {p f : α → Prop}
-- given
  (h : ∀ x | p x, f x)
  (q : α → Prop) :
-- imply
  (∀ x | p x ∧ q x, f x) ∧ ∀ x | p x ∧ ¬q x, f x := by
-- proof
  constructor  -- Split the conjunction into two goals
  ·
    intro x ⟨hpx, _⟩  -- Introduce x and the condition p x ∧ q x
    exact h x hpx      -- Apply hypothesis h using p x
  ·
    intro x ⟨hpx, _⟩  -- Introduce x and the condition p x ∧ ¬q x
    exact h x hpx      -- Apply hypothesis h using p x

@[path]
private lemma forall_split_q_not_q
  {p : α → Prop}
-- given
  (h : ∀ e, p e)
  (q : α → Prop):
-- imply
  (∀ e | q e, p e) ∧ ∀ e | ¬q e, p e := by
-- proof
  constructor <;>
  ·
    intro e h_q
    exact h e


-- created on 2018-04-10
-- updated on 2026-12-13
