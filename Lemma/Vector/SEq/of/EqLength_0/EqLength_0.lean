import Notation.Logic.SEq
import Lemma.Vector.Val.eq.Nil.of.EqLength_0
import Lemma.Vector.HEq.of.Val
import Instance.HEqual.FunctionFin.FunctionFin
open Vector


@[path]
private lemma main
  {a : List.Vector α n}
  {b : List.Vector α m}
-- given
  (h₀ : a.length = 0)
  (h₁ : b.length = 0) :
-- imply
  a ≃ b := by
-- proof
  simp [SEq]
  have h_a := Val.eq.Nil.of.EqLength_0 h₀
  have h_b := Val.eq.Nil.of.EqLength_0 h₁
  simp_all
  apply HEq.of.Val
  simp_all

@[path]
private lemma Fun
  {a : Fin n → α}
  {b : Fin m → α}
-- given
  (h₀ : a.length = 0)
  (h₁ : b.length = 0) :
-- imply
  a ＝ b := by
-- proof
  have hn : n = 0 := h₀
  have hm : m = 0 := h₁
  subst n
  subst m
  refine ⟨rfl, ?_⟩
  apply heq_of_eq
  funext i
  exact Fin.elim0 i


-- created on 2025-05-29
-- updated on 2026-12-05
