import Lemma.Tensor.DataAdd.eq.AddDataS
import Lemma.Tensor.Eq.is.EqDataS
import Instance.HAdd.Tensor.Type.Tensor
open Tensor Vector


@[path]
private lemma main
  [Add α]
-- given
  (X : Tensor α s)
  (δ : α) :
-- imply
  X + δ = X + (⟨List.Vector.replicate s.prod δ⟩ : Tensor α s) := by
-- proof
  conv_lhs => simp [HAdd.hAdd]
  apply Eq.of.EqDataS
  simp [DataAdd.eq.AddDataS]
  ext t
  simp [GetAdd.eq.AddGetS.fin]
  simp [HAdd.hAdd]

@[path]
private lemma ndarray
  [Add α]
-- given
  (X : NDArray α s)
  (δ : α) :
-- imply
  X + δ = X + (⟨fun _ => δ⟩ : NDArray α s) := by
-- proof
  rfl


-- created on 2025-12-04
-- updated on 2026-12-12
