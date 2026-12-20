import Lemma.Tensor.BFn.eq.BFn_KeepdimTensorReplicateProdEraseIdx
open Tensor


@[path]
private lemma main
  [Mul α]
-- given
  (X : Tensor α s)
  (δ : α)
  (d : ℕ) :
-- imply
  X * δ = X * (⟨List.Vector.replicate (s.eraseIdx d).prod δ⟩ : Tensor α (s.eraseIdx d)).keepdim :=
-- proof
  BFn.eq.BFn_KeepdimTensorReplicateProdEraseIdx (f := (· * · : α → α → α)) X δ d

@[path]
private lemma ndarray
  [Mul α]
-- given
  (X : NDArray α s)
  (δ : α)
  (d : ℕ) :
-- imply
  X * δ = X * (⟨fun _ => δ⟩ : NDArray α (s.eraseIdx d)).keepdim :=
-- proof
  BFn.eq.BFn_KeepdimTensorReplicateProdEraseIdx.ndarray (f := (· * ·)) X δ d


-- created on 2025-12-04
-- updated on 2026-12-20
