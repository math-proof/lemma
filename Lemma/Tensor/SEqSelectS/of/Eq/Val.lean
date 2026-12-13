import Lemma.Tensor.SEqSelectS.of.SEq.Val.Val
open Tensor


@[path]
private lemma main
  {X : Tensor α s}
  {d d' : Fin s.length}
  {i : Fin s[d]}
  {i' : Fin s[d']}
-- given
  (h_d : d = d')
  (h_i : i.val = i'.val) :
-- imply
  X.select d i ≃ X.select d' i' := by
-- proof
  apply SEqSelectS.of.SEq.Val.Val _ h_i
  ·
    rfl
  ·
    simp_all [h_d]

@[path]
private lemma ndarray
  {X : NDArray α s}
  {d d' : Fin s.length}
  {i : Fin s[d]}
  {i' : Fin s[d']}
-- given
  (h_d : d = d')
  (h_i : i.val = i'.val) :
-- imply
  X.select d i ＝ X.select d' i' := by
-- proof
  apply SEqSelectS.of.SEq.Val.Val.ndarray _ h_i
  ·
    apply Bool.SEq.of.Eq rfl
  ·
    simp_all [h_d]


-- created on 2026-04-16
-- updated on 2026-12-14
