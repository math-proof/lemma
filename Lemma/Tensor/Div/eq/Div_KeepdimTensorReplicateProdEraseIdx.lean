import Lemma.Tensor.BFn.eq.BFn_KeepdimTensorReplicateProdEraseIdx
open Tensor


@[path]
private lemma main
  [Div α]
-- given
  (X : Tensor α s)
  (δ : α)
  (d : ℕ) :
-- imply
  X / δ = X / (⟨List.Vector.replicate (s.eraseIdx d).prod δ⟩ : Tensor α (s.eraseIdx d)).keepdim :=
-- proof
  BFn.eq.BFn_KeepdimTensorReplicateProdEraseIdx X δ d

@[path]
private lemma ndarray
  [Div α]
-- given
  (X : NDArray α s)
  (δ : α)
  (d : ℕ) :
-- imply
  X / δ = X / (⟨fun _ => δ⟩ : NDArray α (s.eraseIdx d)).keepdim :=
-- proof
  BFn.eq.BFn_KeepdimTensorReplicateProdEraseIdx.ndarray (f := (· / ·)) X δ d


-- created on 2026-08-15
-- updated on 2026-12-20
