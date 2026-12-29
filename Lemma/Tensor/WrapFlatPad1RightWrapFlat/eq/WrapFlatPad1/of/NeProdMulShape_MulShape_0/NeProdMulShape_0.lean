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
  (h₀ : (List.mul_shape s' s'').prod ≠ 0)
  (h₁ : (List.mul_shape s (List.mul_shape s' s'')).prod ≠ 0) :
-- imply
  List.wrapFlat (pad1 s'' (s'.length ⊔ s''.length)) (List.mul_shape s' s'')
    (List.wrapFlat
      (pad1 (List.mul_shape s' s'')
        (s.length ⊔ (List.mul_shape s' s'').length))
      (List.mul_shape s (List.mul_shape s' s'')) i) =
    List.wrapFlat (pad1 s'' (s.length ⊔ s'.length ⊔ s''.length))
      (List.mul_shape s (List.mul_shape s' s'')) i := by
-- proof
  have h := WrapFlatPad1RightWrapFlat.eq.WrapFlatPad1.of.NeProdMulShapeMulShape_0.NeProdMulShape_0 (s := s') (s' := s'') (s'' := s) i h₀ (by simpa only [MulShape.comm] using h₁)
  simp only [MulShape.comm (List.mul_shape s' s'') s,
    max_comm (List.mul_shape s' s'').length s.length,
    max_comm (s'.length ⊔ s''.length) s.length] at h
  rwa [max_assoc]


-- created on 2026-10-07
-- updated on 2026-12-29
