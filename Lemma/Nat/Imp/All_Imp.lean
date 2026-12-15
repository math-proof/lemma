import Lemma.Bool.Cond.of.All_Imp.Cond
open Bool


@[path]
private lemma main
  {f : ℕ → Prop}
-- given
  (h₀ : ∀ n, f n → f (n + 1))
  (n : ℕ) :
-- imply
  f 0 → f n := by
-- proof
  intro h
  apply Cond.of.All_Imp.Cond h h₀


-- created on 2018-04-18
-- updated on 2026-08-28
