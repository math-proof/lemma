module
public import Lemma.Rat.Div.eq.Mul_Inv
public import Lemma.Int.MulSub.eq.SubMulS
open Int Rat


/--
attribute generated:
- [path](?lemma=Rat.Sub_Div.eq.DivSubMul.of.Ne_0)
- [comm](?lemma=Rat.DivSubMul.eq.Sub_Div.of.Ne_0)
-/
@[path, comm]
private lemma main
  [DivisionRing α]
  {b : α}
-- given
  (h : b ≠ 0)
  (x a : α) :
-- imply
  x - a / b = (x * b - a) / b := by
-- proof
  repeat rw [Div.eq.Mul_Inv]
  rw [MulSub.eq.SubMulS]
  simp [h]


-- created on 2025-01-14
-- updated on 2026-12-07
