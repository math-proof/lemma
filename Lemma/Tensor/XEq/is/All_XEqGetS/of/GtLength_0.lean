import Lemma.Tensor.GtLength.of.GtLength_0
import Lemma.Tensor.XEq.is.All_XEqGetS
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.XEq.is.All_XEqGetS.of.GtLength_0)
- [comm](?lemma=Tensor.All_XEqGetS.is.XEq.of.GtLength_0)
- [mp](?lemma=Tensor.All_XEqGetS.of.XEq.GtLength_0)
- [mpr](?lemma=Tensor.XEq.of.All_XEqGetS.GtLength_0)
-/
@[path, comm, mp, mpr]
private lemma main
  [XEq α]
-- given
  (h : s.length > 0)
  (A B : Tensor α s) :
-- imply
  A ≈ B ↔ ∀ i : Fin s[0], A.get ⟨i, by apply GtLength.of.GtLength_0 h⟩ ≈ B.get ⟨i, by apply GtLength.of.GtLength_0 h⟩ := by
-- proof
  match s with
  | [] =>
    contradiction
  | s₀ :: s =>
    apply XEq.is.All_XEqGetS

@[path, comm, mp, mpr]
private lemma ndarray
  [XEq α]
-- given
  (h : s.length > 0)
  (A B : NDArray α s) :
-- imply
  A ≈ B ↔ ∀ i : Fin s[0], A.get ⟨i, by apply GtLength.of.GtLength_0.ndarray h⟩ ≈ B.get ⟨i, by apply GtLength.of.GtLength_0.ndarray h⟩ := by
-- proof
  match s with
  | [] =>
    contradiction
  | s₀ :: s =>
    apply XEq.is.All_XEqGetS.ndarray


-- created on 2025-12-24
-- updated on 2026-12-20
