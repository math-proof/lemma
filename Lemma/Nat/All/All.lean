import Initialize.Tactic.Attr.Basic
open Bool Nat


@[path]
private lemma main
  {m n : ℕ}
  {p : ℕ → Prop}
-- given
  (h : ∀ i < m, p i) :
-- imply
  ∀ i < min m n, p i := by
-- proof
  intro i hi
  simp only [lt_min_iff] at hi
  exact h i hi.1

@[path]
private lemma given_lt_succ
  {n : ℕ}
  {p : ℕ → Prop}
-- given
  (h : ∀ m < n + 1, p m) :
-- imply
  ∀ x < n + 1, p x :=
-- proof
  h


-- created on 2018-12-06
-- updated on 2026-12-13
