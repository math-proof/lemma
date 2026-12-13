import Lemma.Tensor.SEqUnsqueezeS.of.SEq
open Tensor


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h : A ≃ B)
  (h_d : d = d') :
-- imply
  A.unsqueeze d ≃ B.unsqueeze d' := by
-- proof
  subst h_d
  apply SEqUnsqueezeS.of.SEq h

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h : A ＝ B)
  (h_d : d = d') :
-- imply
  (A.unsqueeze d) ＝ (B.unsqueeze d') := by
-- proof
  subst h_d
  apply SEqUnsqueezeS.of.SEq.ndarray h


-- created on 2026-07-10
-- updated on 2026-12-14
