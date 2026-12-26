import Lemma.Tensor.SumStack.as.SumStack_Cast.of.Eq
import Lemma.Tensor.SumStack.of.All_Eq
open Bool Tensor


@[path]
private lemma main
  [AddMonoid α]
  {X : Fin m → Tensor α s}
  {Y : Fin m → Tensor α s'}
-- given
  (h_s : s = s')
  (h : ∀ i : Fin m, X i ≃ Y i) :
-- imply
  ∑ i < m, X i ≃ ∑ i < m, Y i := by
-- proof
  let X' (i : Fin m) : Tensor α s' := cast (congrArg (Tensor α) h_s) X[i]
  exact
    (SumStack.as.SumStack_Cast.of.Eq h_s (X := X)).trans
      (Bool.SEq.of.Eq
        (SumStack.of.All_Eq (n := m) (s := s') (X := X') (Y := Y)
          fun i => EqCast.of.SEq (h i)))

@[path]
private lemma ndarray
  [AddMonoid α]
  {X : Fin m → NDArray α s}
  {Y : Fin m → NDArray α s'}
-- given
  (h_s : s = s')
  (h : ∀ i : Fin m, X[i] ≃ Y[i]) :
-- imply
  ([i : m] X[i]).sum 0 ≃ ([i : m] Y[i]).sum 0 := by
-- proof
  let X' (i : Fin m) : NDArray α s' := cast (congrArg (NDArray α) h_s) X[i]
  exact
    (SumStack.as.SumStack_Cast.of.Eq.ndarray h_s X).trans
      (Bool.SEq.of.Eq
        (SumStack.of.All_Eq.ndarray (n := m) (s := s') (X := X') (Y := Y)
          fun i => EqCast.of.SEq (h i)))


-- created on 2026-07-23
-- updated on 2026-12-25
