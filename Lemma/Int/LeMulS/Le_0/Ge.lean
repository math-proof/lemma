import Lemma.Nat.LeMulS.of.Le.Ge_0
import Lemma.Int.GeNeg_0.Le_0
import Lemma.Int.Mul_Neg.eq.NegMul
import Lemma.Int.Le.GeNegS
open Int Nat


/--
using comm 2 instead of comm 1 since conditions of the lemma is arranged according to the constructor order of multiplication
attribute generated:
- [path](?lemma=Int.LeMulS.Le_0.Ge)
- [comm 2](?lemma=Int.LeMulS.Le_0.Ge)
-/
@[path, comm 2]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  {x a b : α}
-- given
  (h₀ : a ≥ b)
  (h₁ : x ≤ 0) :
-- imply
  a * x ≤ b * x := by
-- proof
  have := GeNeg_0.Le_0 h₁
  have := LeMulS.of.Le.Ge_0 h₀ this
  repeat rw [Mul_Neg.eq.NegMul] at this
  apply Le.GeNegS this


-- created on 2025-03-23
-- updated on 2026-12-31
