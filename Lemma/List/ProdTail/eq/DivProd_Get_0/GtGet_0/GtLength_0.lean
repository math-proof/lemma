import Lemma.Nat.Ne.of.Gt
import Lemma.List.ProdTail.eq.DivProd_Get_0.NeGet_0.NeLength_0
open List Nat


@[path, comm]
private lemma main
  {s : List ℕ}
-- given
  (h₀ : s.length > 0)
  (h₁ : s[0] > 0) :
-- imply
  s.tail.prod = s.prod / s[0] :=
-- proof
  ProdTail.eq.DivProd_Get_0.NeGet_0.NeLength_0
    (Ne.of.Gt h₀)
    (Ne.of.Gt h₁)


-- created on 2025-07-12
