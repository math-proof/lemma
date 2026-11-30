import Lemma.Bool.SEqBFnS.of.SEq.SEq
import Instance.Data.Vector.Vector
open Bool


@[path]
private lemma main
  [Mul α]
  {a b : List.Vector α n}
  {a' b' : List.Vector α n'}
-- given
  (h_a : a ≃ a')
  (h_b : b ≃ b') :
-- imply
  a * b ≃ a' * b' :=
-- proof
  SEqBFnS.of.SEq.SEq h_a h_b (· * ·)

@[path]
private lemma Fun
  [Mul α]
  {a b : Fin n → α}
  {a' b' : Fin n' → α}
-- given
  (h_a : a ≃ a')
  (h_b : b ≃ b') :
-- imply
  a * b ≃ a' * b' :=
-- proof
  SEqBFnS.of.SEq.SEq h_a h_b (· * ·)


-- created on 2026-07-11
-- updated on 2026-11-29
