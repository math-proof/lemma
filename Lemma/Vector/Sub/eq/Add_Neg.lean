import Lemma.Vector.GetAdd.eq.AddGet
import Lemma.Vector.GetSub.eq.SubGet
open Vector Int


/--
attribute generated:
- [path](?lemma=Vector.Sub.eq.Add_Neg)
- [comm](?lemma=Vector.Add_Neg.eq.Sub)
-/
@[path, comm]
private lemma main
  [SubNegMonoid α]
-- given
  (x : List.Vector α n)
  (a : α) :
-- imply
  x - a = x + -a := by
-- proof
  ext i
  rw [GetAdd.eq.AddGet.fin]
  rw [GetSub.eq.SubGet.fin]
  rw [Sub.eq.Add_Neg]

@[path, comm]
private lemma Fun
  [SubNegMonoid α]
-- given
  (x : Fin n → α)
  (a : α) :
-- imply
  x - a = x + -a := by
-- proof
  funext i
  change x[i] - a = x[i] + -a
  rw [Int.Sub.eq.Add_Neg]


-- created on 2025-12-03
-- updated on 2026-12-07
