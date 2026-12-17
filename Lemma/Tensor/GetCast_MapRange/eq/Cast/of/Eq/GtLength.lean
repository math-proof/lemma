import Lemma.Bool.EqCast.of.SEq
import Lemma.Tensor.EqGetCast_MapRange.of.Eq.GtLength
open Tensor Bool


@[path]
private lemma main
-- given
  (h₀ : i < n)
  (h₁ : s = s')
  (f : Fin n → Tensor α s) :
-- imply
  (cast (congrArg (fun s ↦ List.Vector (Tensor α s) n) h₁) ((List.Vector.range n).map f))[i] = cast (by rw [h₁]) (f ⟨i, h₀⟩) := by
-- proof
  apply Eq_Cast.of.SEq
  apply EqGetCast_MapRange.of.Eq.GtLength h₀ h₁

@[path]
private lemma ndarray
-- given
  (h₀ : i < n)
  (h₁ : s = s')
  (f : Fin n → NDArray α s) :
-- imply
  (cast (congrArg (fun s => Fin n → NDArray α s) h₁) f) ⟨i, h₀⟩ = cast (by rw [h₁]) (f ⟨i, h₀⟩) := by
-- proof
  apply Eq_Cast.of.SEq
  exact EqGetCast_MapRange.of.Eq.GtLength.ndarray h₀ h₁ f


-- created on 2025-07-15
-- updated on 2026-12-15
