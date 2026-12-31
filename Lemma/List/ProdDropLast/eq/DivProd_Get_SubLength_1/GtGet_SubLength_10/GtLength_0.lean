import Lemma.List.Prod.eq.MulGet_SubLength_1ProdDropLast.GtLength_0
import Lemma.Nat.Div.of.Eq
open List Nat


@[path, comm]
private lemma main
  {s : List ℕ}
-- given
  (h₀ : s.length > 0)
  (h₁ : s[s.length - 1] > 0) :
-- imply
  s.dropLast.prod = s.prod / s[s.length - 1] := by
-- proof
  have h_prod := Prod.eq.MulGet_SubLength_1ProdDropLast.GtLength_0 h₀
  have h_div := Div.of.Eq h_prod s[s.length - 1]
  simp [h₁] at h_div
  exact h_div.symm


-- created on 2026-04-16
-- updated on 2026-12-31
