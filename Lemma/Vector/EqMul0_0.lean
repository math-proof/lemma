import Lemma.Nat.EqMul0_0
import Lemma.Vector.EqGet0_0
import Lemma.Vector.GetMul.eq.MulGet
open Vector Nat


/--
attribute generated:
- [path](?lemma=Vector.EqMul0_0)
- [subst 0](?lemma=Vector.EqMul0_0)
-/
@[path, subst 0]
private lemma main
  [MulZeroClass α]
  {n : ℕ}
-- given
  (a : α) :
-- imply
  (0 : List.Vector α n) * a = 0 := by
-- proof
  ext i
  rw [GetMul.eq.MulGet.fin]
  rw [EqGet0_0.fin]
  apply EqMul0_0

@[path, subst 0]
private lemma Fun
  [MulZeroClass α]
  {n : ℕ}
-- given
  (a : α) :
-- imply
  (0 : Fin n → α) * a = 0 := by
-- proof
  ext i
  exact EqMul0_0


-- created on 2025-12-08
-- updated on 2026-11-29
