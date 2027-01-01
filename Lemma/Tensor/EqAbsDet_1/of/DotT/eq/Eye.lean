import Lemma.Tensor.EqSquareDet_1.of.DotT.eq.Eye
import Lemma.Tensor.EqAbs_1.of.EqSquare_1
import Def.Tensor.Tensor.Nat
open Tensor


@[path]
private lemma main
  [CommRing α] [CharZero α] [LinearOrder α] [IsStrictOrderedRing α]
  {X : Tensor α [n, n]}
-- given
  (h : Xᵀ ⬝ᵥ X = Tensor.eye (α := α) n) :
-- imply
  |X.det| = 1 := by
-- proof
  exact EqAbs_1.of.EqSquare_1 (a := (X.det : Tensor α [])) (EqSquareDet_1.of.DotT.eq.Eye h)

@[path]
private lemma ndarray
  [CommRing α] [CharZero α] [LinearOrder α] [IsStrictOrderedRing α]
  {X : NDArray α [n, n]}
-- given
  (h : X.T ⬝ᵥ X = NDArray.eye (α := α) n) :
-- imply
  |X.det| = 1 :=
-- proof
  EqAbs_1.of.EqSquare_1.ndarray (a := (X.det : NDArray α [])) (EqSquareDet_1.of.DotT.eq.Eye.ndarray h)


-- created on 2026-09-07
-- updated on 2026-12-30
