import Lemma.Tensor.DotT.eq.Dot
import Lemma.Tensor.EqTT
import Def.Tensor.Tensor_Set.Nat.FinLength
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Dot_T.eq.Dot)
- [comm](?lemma=Tensor.Dot.eq.Dot_T)
-/
@[path, comm]
private lemma main
  [CommMagma α] [AddCommMonoid α]
-- given
  (A : Tensor α [n])
  (X : Tensor α [n, n]) :
-- imply
  A ⬝ᵥ Xᵀ = X ⬝ᵥ A := by
-- proof
  apply Eq.trans (DotT.eq.Dot Xᵀ A).symm
  exact congrArg (fun t : Tensor α [n, n] => t ⬝ᵥ A) (EqTT X)

@[path, comm]
private lemma ndarray
  [CommMagma α] [AddCommMonoid α]
-- given
  (A : NDArray α [n])
  (X : NDArray α [n, n]) :
-- imply
  A ⬝ᵥ X.T = X ⬝ᵥ A := by
-- proof
  apply Eq.trans (DotT.eq.Dot.ndarray X.T A).symm
  exact congrArg (fun t : NDArray α [n, n] => t ⬝ᵥ A) (EqTT.ndarray X)

@[path, comm]
private lemma resize
  [CommMagma α] [AddCommMonoid α]
-- given
  (A : Tensor α [n'])
  (X : Tensor α [n, n]) :
-- imply
  A ⬝ᵥ Xᵀ = X ⬝ᵥ A := by
-- proof
  apply Eq.trans (DotT.eq.Dot.resize Xᵀ A).symm
  exact congrArg (fun t : Tensor α [n, n] => t ⬝ᵥ A) (EqTT X)

@[path, comm]
private lemma ndarray_resize
  [CommMagma α] [AddCommMonoid α]
-- given
  (A : NDArray α [n'])
  (X : NDArray α [n, n]) :
-- imply
  A ⬝ᵥ X.T = X ⬝ᵥ A := by
-- proof
  apply Eq.trans (DotT.eq.Dot.ndarray_resize X.T A).symm
  exact congrArg (fun t : NDArray α [n, n] => t ⬝ᵥ A) (EqTT.ndarray X)


-- created on 2026-09-03
-- updated on 2026-12-30
