import Theorem.Int.Sub.eq.Add_Neg
import Lemma.Int.EqNegNeg
open Int


/--
attribute generated:
- [path](?lemma=Int.Add.eq.Sub_Neg)
- [comm](?lemma=Int.Add.eq.Sub_Neg)
-/
@[path, comm]
private lemma main
  [AddGroup α]
-- given
  (a b : α) :
-- imply
  a + b = a - -b := by
-- proof
  rw [Sub.eq.Add_Neg]
  rw [EqNegNeg]


-- created on 2025-03-16
-- updated on 2026-11-21
