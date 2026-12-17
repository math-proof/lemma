import Lemma.Tensor.SEqGetS.of.SEq.GtLength
import Lemma.Tensor.GtLength.of.GtLength_0
import Lemma.Vector.SEq.SEq.SEqUFnS
import Lemma.Bool.SEq.is.Eq
open Tensor Bool Vector


@[path]
private lemma main
  {X : Tensor α s}
  {X' : Tensor α s'}
  {g : List ℕ → List ℕ}
-- given
  (h : s.length > 0)
  (h_X : X ≃ X')
  (i : Fin s[0])
  (f : (s : List ℕ) → Tensor α s → Tensor α (g s)) :
-- imply
  have := h_X.left
  have := GtLength.of.GtLength_0 h X i
  have := GtLength.of.GtLength_0 (by grind) X' ⟨i, by grind⟩
  f s.tail X[i] ≃ f s'.tail X'[i] := by
-- proof
  intro _ h_i _
  apply SEq.SEq.SEqUFnS
  apply SEqGetS.of.SEq.GtLength h_i h_X


-- created on 2025-07-13
-- updated on 2026-12-15
