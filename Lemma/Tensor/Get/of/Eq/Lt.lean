import Lemma.Tensor.Eq.is.All_EqGetS
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Get.of.Eq.Lt)
- [fin](?lemma=Tensor.Get.of.Eq.Lt.fin)
-/
@[path, fin]
private lemma main
  {X Y : Tensor α (m :: s)}
-- given
  (h₀ : n < m)
  (h₁ : X = Y) :
-- imply
  X[n] = Y[n] := by
-- proof
  have h_gets := All_EqGetS.of.Eq h₁
  specialize h_gets ⟨n, h₀⟩
  simp [GetElem.getElem] at h_gets ⊢
  assumption

@[path]
private lemma ndarray
  {X Y : NDArray α (m :: s)}
-- given
  (h₀ : n < m)
  (h₁ : X = Y) :
-- imply
  X[n] = Y[n] := by
-- proof
  have h_gets := All_EqGetS.of.Eq.ndarray h₁
  specialize h_gets ⟨n, h₀⟩
  simp [GetElem.getElem] at h_gets ⊢
  assumption


-- created on 2025-09-29
-- updated on 2026-12-20
