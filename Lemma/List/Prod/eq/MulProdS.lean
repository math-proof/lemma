module
public import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [Monoid α]
-- given
  (s : List α)
  (i : ℕ) :
-- imply
  s.prod = (s.take i).prod * (s.drop i).prod :=
-- proof
  (congrArg List.prod (s.take_append_drop i)).symm.trans List.prod_append

@[path]
private lemma Comm
  [CommMonoid α]
-- given
  (s : List α)
  (i : ℕ) :
-- imply
  s.prod = (s.drop i).prod * (s.take i).prod :=
-- proof
  (main s i).trans (mul_comm _ _)


-- created on 2025-06-08
-- updated on 2026-12-06
