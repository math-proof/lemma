import Lemma.Bool.SEqBFnS.of.SEq.SEq
import Instance.Data.Vector.Vector
import Instance.HEqual.FunctionFin.FunctionFin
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
  (h_a : a ＝ a')
  (h_b : b ＝ b') :
-- imply
  a * b ＝ a' * b' := by
-- proof
  have h_n := h_a.left
  subst h_n
  refine ⟨rfl, heq_of_eq ?_⟩
  rw [eq_of_heq h_a.right, eq_of_heq h_b.right]


-- created on 2026-07-11
-- updated on 2026-12-07
