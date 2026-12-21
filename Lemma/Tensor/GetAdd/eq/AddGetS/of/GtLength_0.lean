import Lemma.Tensor.GetAdd.eq.AddGetS
import Lemma.Tensor.GtLength.of.GtLength_0
open Tensor


@[path]
private lemma main
  [Add α]
  {s : List ℕ}
-- given
  (h : s.length > 0)
  (A B : Tensor α s)
  (i : Fin s[0]) :
-- imply
  (A + B).get ⟨i, by apply GtLength.of.GtLength_0 h⟩ = A.get ⟨i, by apply GtLength.of.GtLength_0 h⟩ + B.get ⟨i, by apply GtLength.of.GtLength_0 h⟩ := by
-- proof
  match s with
  | [] =>
    contradiction
  | s₀ :: s =>
    erw [GetAdd.eq.AddGetS.fin]
    rfl

@[path]
private lemma ndarray
  [Add α]
  {s : List ℕ}
-- given
  (h : s.length > 0)
  (A B : NDArray α s)
  (i : Fin s[0]) :
-- imply
  (A + B).get ⟨i, by apply GtLength.of.GtLength_0.ndarray h⟩ = A.get ⟨i, by apply GtLength.of.GtLength_0.ndarray h⟩ + B.get ⟨i, by apply GtLength.of.GtLength_0.ndarray h⟩ := by
-- proof
  match s with
  | [] =>
    contradiction
  | s₀ :: s =>
    rfl


-- created on 2025-11-06
-- updated on 2026-12-21
