import Lemma.List.Prod.eq.MulGet_0ProdTail.NeLength_0
import Lemma.Nat.Div.of.Eq
open List Nat


@[path]
private lemma main
  {s : List ℕ}
-- given
  (h₀: s.length ≠ 0)
  (h₁: s[0] ≠ 0) :
-- imply
  s.tail.prod = s.prod / s[0] := by
-- proof
  have h_prod := Prod.eq.MulGet_0ProdTail.NeLength_0 h₀
  have h_div := Div.of.Eq h_prod s[0]
  simp [h₁] at h_div
  exact h_div.symm


-- created on 2024-07-01
