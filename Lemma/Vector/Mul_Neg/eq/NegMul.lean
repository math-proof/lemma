import Lemma.Int.Mul_Neg.eq.NegMul
import Lemma.Vector.GetMul.eq.MulGet
import Lemma.Vector.GetMul.eq.MulGetS
import Lemma.Vector.GetNeg.eq.NegGet
open Int Vector


/--
attribute generated:
- [path](?lemma=Vector.Mul_Neg.eq.NegMul)
- [comm](?lemma=Vector.Mul_Neg.eq.NegMul)
-/
@[path, comm]
private lemma main
  [Mul α] [HasDistribNeg α]
-- given
  (x y : List.Vector α n) :
-- imply
  x * -y = -(x * y) := by
-- proof
  ext k
  rw [GetMul.eq.MulGetS.fin]
  rw [GetNeg.eq.NegGet.fin]
  rw [Int.Mul_Neg.eq.NegMul]
  rw [GetNeg.eq.NegGet.fin]
  rw [GetMul.eq.MulGetS.fin]

@[path, comm]
private lemma Fun
  [Mul α] [HasDistribNeg α]
-- given
  (x y : Fin n → α) :
-- imply
  x * -y = -(x * y) := by
-- proof
  ext k
  exact Mul_Neg.eq.NegMul x[k] y[k]

@[path, comm]
private lemma scalar
  [Mul α] [HasDistribNeg α]
-- given
  (x : List.Vector α n)
  (a : α) :
-- imply
  x * -a = -(x * a) := by
-- proof
  ext k
  rw [GetMul.eq.MulGet.fin]
  rw [Int.Mul_Neg.eq.NegMul]
  rw [GetNeg.eq.NegGet.fin]
  rw [GetMul.eq.MulGet.fin]

@[path, comm]
private lemma Fun_scalar
  [Mul α] [HasDistribNeg α]
-- given
  (x : Fin n → α)
  (a : α) :
-- imply
  x * -a = -(x * a) := by
-- proof
  ext k
  exact Mul_Neg.eq.NegMul x[k] a


-- created on 2026-09-02
-- updated on 2026-11-30
