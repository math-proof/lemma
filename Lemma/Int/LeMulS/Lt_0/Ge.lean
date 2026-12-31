import Lemma.Int.LeMulS.Le_0.Ge
import Lemma.Nat.Le.of.Lt
open Nat Int

/--
using comm2 for similar reason of Int.LeMulS.Le_0.Ge
attribute generated:
- [path](?lemma=Int.LeMulS.Lt_0.Ge)
- [comm 2](?lemma=Int.LeMulS.Lt_0.Ge)
-/
@[path, comm 2]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  {x a b : α}
-- given
  (h₀ : a ≥ b)
  (h₁ : x < 0) :
-- imply
  a * x ≤ b * x := by
-- proof
  apply LeMulS.Le_0.Ge h₀
  apply Le.of.Lt h₁


-- created on 2019-10-27
-- updated on 2025-03-30
