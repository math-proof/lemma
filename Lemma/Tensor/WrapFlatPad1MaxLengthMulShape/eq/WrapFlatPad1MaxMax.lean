import Lemma.Tensor.MaxLengthMulShape.eq.MaxMax
open Tensor


@[path]
private lemma main
-- given
  (s s' s'' : List ℕ)
  (i : ℕ) :
-- imply
  List.wrapFlat (pad1 s'' ((List.mul_shape s s').length ⊔ s''.length))
    (List.mul_shape (List.mul_shape s s') s'') i =
    List.wrapFlat (pad1 s'' (s.length ⊔ s'.length ⊔ s''.length))
      (List.mul_shape (List.mul_shape s s') s'') i := by
-- proof
  rw [MaxLengthMulShape.eq.MaxMax]


-- created on 2026-10-07
-- updated on 2026-12-29
