import Lemma.Int.NegMul.eq.MulNeg
import Lemma.Vector.GetMul.eq.MulGet
open Int Vector


/--
attribute generated:
- [path](?lemma=Vector.NegMul.eq.MulNeg)
- [comm](?lemma=Vector.NegMul.eq.MulNeg)
- [scalar](?lemma=Vector.NegMul.eq.MulNeg)
- [comm.scalar](?lemma=Vector.NegMul.eq.MulNeg)
-/
@[path, comm]
private lemma main
  [Mul α] [HasDistribNeg α]
-- given
  (x y : List.Vector α n) :
-- imply
  -(x * y) = -x * y := by
-- proof
  ext k
  rw [GetNeg.eq.NegGet.fin]
  rw [GetMul.eq.MulGetS.fin]
  rw [Int.NegMul.eq.MulNeg]
  rw [GetMul.eq.MulGetS.fin]
  rw [GetNeg.eq.NegGet.fin]


@[path, comm]
private lemma scalar
  [Mul α] [HasDistribNeg α]
-- given
  (x : List.Vector α n)
  (a : α) :
-- imply
  -(x * a) = -x * a := by
-- proof
  ext k
  rw [GetNeg.eq.NegGet.fin]
  rw [GetMul.eq.MulGet.fin]
  rw [Int.NegMul.eq.MulNeg]
  rw [GetMul.eq.MulGet.fin]
  rw [GetNeg.eq.NegGet.fin]


-- created on 2026-01-02
-- updated on 2026-09-02
