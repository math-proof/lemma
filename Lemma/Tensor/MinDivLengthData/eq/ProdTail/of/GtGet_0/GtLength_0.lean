import Lemma.Tensor.MinDivLengthData.eq.ProdTail.of.GtLength_0
open Tensor


@[path]
private lemma main
-- given
  (h₀ : s.length > 0)
  (h₁ : i < s[0])
  (X : Tensor α s) :
-- imply
  X.data.length / s[0] ⊓ (s.prod - i * (X.data.length / s[0])) = s.tail.prod := by
-- proof
  let i' : Fin s[0] := ⟨i, h₁⟩
  have h_i : i' = i := rfl
  have := MinDivLengthData.eq.ProdTail.of.GtLength_0 h₀ X i'
  simp_all

@[path]
private lemma ndarray
-- given
  (h₀ : s.length > 0)
  (h₁ : i < s[0])
  (X : NDArray α s) :
-- imply
  X.data.length / s[0] ⊓ (s.prod - i * (X.data.length / s[0])) = s.tail.prod := by
-- proof
  let i' : Fin s[0] := ⟨i, h₁⟩
  have h_i : i' = i := rfl
  have := MinDivLengthData.eq.ProdTail.of.GtLength_0.ndarray h₀ X i'
  simp_all


-- created on 2025-06-29
-- updated on 2026-12-17
