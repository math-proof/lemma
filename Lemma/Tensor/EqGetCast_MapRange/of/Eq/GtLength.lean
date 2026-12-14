import Lemma.Tensor.EqGetCast_MapRange.of.Eq
open Tensor


@[path]
private lemma main
-- given
  (h₀ : i < n)
  (h₁ : s = s')
  (f : Fin n → Tensor α s) :
-- imply
  (cast (congrArg (fun s ↦ List.Vector (Tensor α s) n) h₁) ((List.Vector.range n).map f))[i] ≃ f ⟨i, h₀⟩ := by
-- proof
  have := EqGetCast_MapRange.of.Eq h₁ f ⟨i, h₀⟩
  simp_all

@[path]
private lemma ndarray
-- given
  (h₀ : i < n)
  (h₁ : s = s')
  (f : Fin n → NDArray α s) :
-- imply
  (cast (congrArg (fun s => Fin n → NDArray α s) h₁) f) ⟨i, h₀⟩ ≃ f ⟨i, h₀⟩ :=
-- proof
  EqGetCast_MapRange.of.Eq.ndarray h₁ f ⟨i, h₀⟩


-- created on 2025-06-29
-- updated on 2026-12-14
