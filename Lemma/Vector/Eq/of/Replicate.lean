import Lemma.Vector.Get.of.Eq.Lt
import Lemma.Vector.EqGetReplicate.of.Lt
open Vector


@[path]
private lemma main
-- given
  (h_n : n > 0)
  (h : List.Vector.replicate n a = List.Vector.replicate n b) :
-- imply
  a = b := by
-- proof
  have := Get.of.Eq.Lt h_n h
  repeat rw [EqGetReplicate.of.Lt] at this
  assumption

@[path]
private lemma Fun
-- given
  (h_n : n > 0)
  (h : Function.replicate n a = Function.replicate n b) :
-- imply
  a = b := by
-- proof
  have h0 := congrFun h ⟨0, h_n⟩
  simp [Function.replicate] at h0
  exact h0


-- created on 2025-07-06
-- updated on 2026-12-02
