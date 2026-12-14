import Lemma.Tensor.XEq.is.XEqDataS
import Lemma.Vector.XEqExpS.of.XEq_0
import Instance.Data.Tensor.Exp
open Tensor Vector Exp


@[path]
private lemma main
  {X Y : Tensor ℝ* s}
-- given
  (h : X - Y ≈ 0) :
-- imply
  exp X ≈ exp Y := by
-- proof
  simp [exp]
  apply XEq.of.XEqDataS
  simp
  have h := XEqDataS.of.XEq h
  have := XEqExpS.of.XEq_0 h
  rwa [exp] at this

@[path]
private lemma ndarray
  {X Y : NDArray ℝ* s}
-- given
  (h : X - Y ≈ 0) :
-- imply
  exp X ≈ exp Y := by
-- proof
  simp [exp]
  apply XEqDataS.of.XEq.ndarray
  have h := XEqDataS.of.XEq.ndarray h
  intro i
  have hi := h i
  change (X.data i - Y.data i) ≈ 0 at hi
  apply Hyperreal.XEqExpS.of.InfinitesimalSub
  apply Hyperreal.Infinitesimal.of.XEq_0
  exact hi


-- created on 2025-12-24
-- updated on 2026-12-14
