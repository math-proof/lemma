import Def.Data.Tensor.Softmax
import Lemma.Vector.SEq.SEq.SEqUFnS
import Def.Data.Tensor.Defs
import Def.Logic.SEq
import Instance.HEqual.Tensor.Tensor
import Notation.Logic.HEqual
open Bool Vector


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
  SEq.SEq.SEqUFnS h (fun {s : List ℕ} (X : Tensor α s) => X.softmax i)

@[path]
private lemma ndarray
  [Exp α]
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h : A ＝ B)
  (i : ℕ) :
-- imply
  (A.softmax i) ＝ (B.softmax i) :=
-- proof
  SEq.SEq.SEqUFnS h (fun {s : List ℕ} (X : NDArray α s) => X.softmax i)


-- created on 2025-10-31
-- updated on 2026-12-15
