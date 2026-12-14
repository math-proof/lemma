import Lemma.Tensor.MulShape.comm
import Lemma.Tensor.WrapFlatPad1RightWrapFlat.eq.WrapFlatPad1.of.NeProdMulShapeMulShape_0.NeProdMulShape_0
open Tensor


/--
Wrapping `C` through `B.mul C`, then through `A.mul (B.mul C)`.
-/
@[path]
private lemma main
  {s s' s'' : List ℕ}
-- given
  (i : ℕ)
  (hBC : (mul_shape s' s'').prod ≠ 0)
  (hout : (mul_shape s (mul_shape s' s'')).prod ≠ 0) :
-- imply
  wrapFlat (pad1 s'' (s'.length ⊔ s''.length)) (mul_shape s' s'')
    (wrapFlat
      (pad1 (mul_shape s' s'')
        (s.length ⊔ (mul_shape s' s'').length))
      (mul_shape s (mul_shape s' s'')) i) =
    wrapFlat (pad1 s'' (s.length ⊔ s'.length ⊔ s''.length))
      (mul_shape s (mul_shape s' s'')) i := by
-- proof
  have h := WrapFlatPad1RightWrapFlat.eq.WrapFlatPad1.of.NeProdMulShapeMulShape_0.NeProdMulShape_0 (s := s') (s' := s'') (s'' := s) i hBC (by simpa only [MulShape.comm] using hout)
  simp only [MulShape.comm (mul_shape s' s'') s,
    max_comm (mul_shape s' s'').length s.length,
    max_comm (s'.length ⊔ s''.length) s.length] at h
  rwa [max_assoc]


-- created on 2026-10-07
-- updated on 2026-12-14
