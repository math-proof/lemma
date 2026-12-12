import Lemma.Tensor.Data.eq.FlattenMapRange
open Tensor


@[path]
private lemma main
-- given
  (X : Tensor α (s₀ :: s)) :
-- imply
  X.data = ((List.Vector.range s₀).map fun i => X.toVector[i].data).flatten := by
-- proof
  have := Data.eq.FlattenMapRange X
  simp [GetElem.getElem] at this
  simp [Tensor.get] at this
  rw [this]
  congr

@[path]
private lemma ndarray
-- given
  (X : NDArray α (s₀ :: s)) :
-- imply
  X.data = (fun i : Fin s₀ => (X.toVector i).data).flatten := by
-- proof
  funext k
  unfold Function.flatten
  change X.data k = X.data ⟨k.divNat.val * s.prod + k.modNat.val, _⟩
  congr 1
  apply Fin.ext
  have h := Nat.div_add_mod k.val s.prod
  rw [Nat.mul_comm s.prod (k.val / s.prod)] at h
  rwa [eq_comm]


-- created on 2025-05-18
-- updated on 2026-12-12
