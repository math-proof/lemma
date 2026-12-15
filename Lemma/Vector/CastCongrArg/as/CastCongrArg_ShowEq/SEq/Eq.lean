import Lemma.Bool.Cast.of.SEq.Eq
open Bool


@[path]
private lemma left
  {V : α → Sort v}
  {a : V n_a}
  {b : V n_b}
-- given
  (h_a : n_a = n)
  (h_eq : a ≃ b) :
-- imply
  cast (congrArg V h_a) a ≃ cast (congrArg V (show n_b = n by rwa [← h_eq.left])) b := by
-- proof
  have := Cast.of.SEq.Eq.left h_a h_eq
  aesop

@[path]
private lemma main
  {V : α → Sort v}
  {a : V n_a}
  {b : V n_b}
-- given
  (h_b : n_b = n)
  (h_eq : a ≃ b) :
-- imply
  cast (congrArg V (show n_a = n by rwa [h_eq.left])) a ≃ cast (congrArg V h_b) b := by
-- proof
  have := Cast.of.SEq.Eq h_b h_eq
  aesop


-- created on 2025-10-06
-- updated on 2026-12-15
