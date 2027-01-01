import Theorem.Data.Set.Sets
import Lemma.Int.Le0Sub.is.Ge
import Lemma.Int.Ge0Sub.is.Le
import Lemma.Int.LeMul.Le_0.Ge_0
open Int


@[path]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  {a b : α}
-- given
  (h : x ∈ Icc a b) :
-- imply
  (x - a) * (x - b) ≤ 0 := by
-- proof
  let ⟨h₀, h₁⟩ := h
  have h₀ := sub_nonneg.mpr h₀
  have h₁ := Ge0Sub.of.Le h₁
  have := LeMul.Le_0.Ge_0 h₀ h₁
  assumption


-- created on 2025-03-30
-- updated on 2027-01-01
