import Lemma.Tensor.Eq.is.All_EqGetS
import Lemma.Tensor.GtLength.of.GtLength_0
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Eq.is.All_EqGetS.of.GtLength_0)
- [comm](?lemma=Tensor.All_EqGetS.is.Eq.of.GtLength_0)
- [mp](?lemma=Tensor.All_EqGetS.of.Eq.GtLength_0)
- [mpr](?lemma=Tensor.Eq.of.All_EqGetS.GtLength_0)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (h : s.length > 0)
  (A B : Tensor α s) :
-- imply
  A = B ↔ ∀ i : Fin s[0], A.get ⟨i, by apply GtLength.of.GtLength_0 h⟩ = B.get ⟨i, by apply GtLength.of.GtLength_0 h⟩ := by
-- proof
  match s with
  | [] =>
    contradiction
  | s₀ :: s =>
    apply Eq.is.All_EqGetS

@[path, comm, mp, mpr]
private lemma ndarray
-- given
  (h : s.length > 0)
  (A B : NDArray α s) :
-- imply
  A = B ↔ ∀ i : Fin s[0], A.get ⟨i, by apply GtLength.of.GtLength_0.ndarray h⟩ = B.get ⟨i, by apply GtLength.of.GtLength_0.ndarray h⟩ := by
-- proof
  match s with
  | [] =>
    contradiction
  | s₀ :: s =>
    apply Eq.is.All_EqGetS.ndarray


-- created on 2025-11-06
-- updated on 2026-12-20
