import Lemma.Hyperreal.NotInfiniteMul.of.NotInfinite.NotInfinite
import Lemma.Tensor.DataMul.eq.MulDataS
import Lemma.Tensor.NotInfiniteGetData
open Hyperreal Tensor


/--
attribute generated:
- [path](?lemma=Tensor.NotInfiniteGetDataMul)
- [fin](?lemma=Tensor.NotInfiniteGetDataMul.fin)
-/
@[path, fin]
private lemma main
-- given
  (A B : Tensor ℝ s)
  (i : Fin s.prod) :
-- imply
  ¬((A : Tensor ℝ* s) * (B : Tensor ℝ* s)).data[i] → ∞ := by
-- proof
  intro h
  rw [DataMul.eq.MulDataS (A := (A : Tensor ℝ* s)) (B := (B : Tensor ℝ* s))] at h
  simp only [GetElem.getElem, Vector.GetMul.eq.MulGetS.fin] at h
  exact absurd h (NotInfiniteMul.of.NotInfinite.NotInfinite (NotInfiniteGetData A i) (NotInfiniteGetData B i))

@[path]
private lemma ndarray
-- given
  (A B : NDArray ℝ s)
  (i : Fin s.prod) :
-- imply
  ¬((A : NDArray ℝ* s) * (B : NDArray ℝ* s)).data i → ∞ := by
-- proof
  intro h
  exact absurd h (NotInfiniteMul.of.NotInfinite.NotInfinite
    (NotInfiniteGetData.ndarray A i) (NotInfiniteGetData.ndarray B i))


-- created on 2026-08-08
-- updated on 2026-12-13
