import Def.Data.Tensor.Softmax
import Lemma.Bool.SEqUFnS.of.SEq
open Bool


@[path]
private lemma main
  [Exp α]
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h : A ≃ B)
  (i : ℕ) :
-- imply
  A.softmax i ≃ B.softmax i :=
-- proof
  SEqUFnS.of.SEq h (fun {s : List ℕ} (X : Tensor α s) => X.softmax i)

@[path]
private lemma ndarray
  [Exp α]
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h : SEq (Vector := fun shape => NDArray α shape) A B)
  (i : ℕ) :
-- imply
  SEq (Vector := fun shape => NDArray α shape) (A.softmax i) (B.softmax i) :=
-- proof
  SEqUFnS.of.SEq h (fun {s : List ℕ} (X : NDArray α s) => X.softmax i)


-- created on 2025-10-31
-- updated on 2026-12-11
