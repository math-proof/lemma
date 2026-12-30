import Lemma.Tensor.AddHstackS.eq.HstackAddS
import Lemma.Tensor.Dot_Hstack.eq.HstackDotS
import Lemma.Tensor.DotAppend.eq.AppendDotS
import Lemma.Tensor.DotHstack.eq.AddDotS
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.DotAppendSHstackS.eq.AppendHstackSAddSDotS)
- [comm](?lemma=Tensor.AppendHstackSAddSDotS.eq.DotAppendSHstackS)
-/
@[path, comm]
private lemma main
  [Mul α] [AddCommMonoid α]
-- given
  (A : Tensor α [n, k])
  (B : Tensor α [n, l])
  (C : Tensor α [m, k])
  (D : Tensor α [m, l])
  (X : Tensor α [k, p])
  (Y : Tensor α [k, q])
  (U : Tensor α [l, p])
  (V : Tensor α [l, q]) :
-- imply
  (Tensor.vstack (A.hstack B) (C.hstack D)) ⬝ᵥ (Tensor.vstack (X.hstack Y) (U.hstack V)) = Tensor.vstack ((id (α := Tensor α [n, p]) (A ⬝ᵥ X) + id (α := Tensor α [n, p]) (B ⬝ᵥ U)).hstack (id (α := Tensor α [n, q]) (A ⬝ᵥ Y) + id (α := Tensor α [n, q]) (B ⬝ᵥ V))) ((id (α := Tensor α [m, p]) (C ⬝ᵥ X) + id (α := Tensor α [m, p]) (D ⬝ᵥ U)).hstack (id (α := Tensor α [m, q]) (C ⬝ᵥ Y) + id (α := Tensor α [m, q]) (D ⬝ᵥ V))) := by
-- proof
  rw [DotAppend.eq.AppendDotS (A.hstack B) (C.hstack D) (Tensor.vstack (X.hstack Y) (U.hstack V))]
  simp only [id]
  rw [DotHstack.eq.AddDotS A B (X.hstack Y) (U.hstack V), DotHstack.eq.AddDotS C D (X.hstack Y) (U.hstack V)]
  rw [Dot_Hstack.eq.HstackDotS A X Y, Dot_Hstack.eq.HstackDotS B U V, Dot_Hstack.eq.HstackDotS C X Y, Dot_Hstack.eq.HstackDotS D U V]
  have hAdd0 := AddHstackS.eq.HstackAddS (id (α := Tensor α [n, p]) (A ⬝ᵥ X)) (id (α := Tensor α [n, p]) (B ⬝ᵥ U)) (id (α := Tensor α [n, q]) (A ⬝ᵥ Y)) (id (α := Tensor α [n, q]) (B ⬝ᵥ V))
  have hAdd1 := AddHstackS.eq.HstackAddS (id (α := Tensor α [m, p]) (C ⬝ᵥ X)) (id (α := Tensor α [m, p]) (D ⬝ᵥ U)) (id (α := Tensor α [m, q]) (C ⬝ᵥ Y)) (id (α := Tensor α [m, q]) (D ⬝ᵥ V))
  grind

@[path, comm]
private lemma ndarray
  [Mul α] [AddCommMonoid α]
-- given
  (A : NDArray α [n, k])
  (B : NDArray α [n, l])
  (C : NDArray α [m, k])
  (D : NDArray α [m, l])
  (X : NDArray α [k, p])
  (Y : NDArray α [k, q])
  (U : NDArray α [l, p])
  (V : NDArray α [l, q]) :
-- imply
  (NDArray.vstack (A.hstack B) (C.hstack D)) ⬝ᵥ (NDArray.vstack (X.hstack Y) (U.hstack V)) = NDArray.vstack ((id (α := NDArray α [n, p]) (A ⬝ᵥ X) + id (α := NDArray α [n, p]) (B ⬝ᵥ U)).hstack (id (α := NDArray α [n, q]) (A ⬝ᵥ Y) + id (α := NDArray α [n, q]) (B ⬝ᵥ V))) ((id (α := NDArray α [m, p]) (C ⬝ᵥ X) + id (α := NDArray α [m, p]) (D ⬝ᵥ U)).hstack (id (α := NDArray α [m, q]) (C ⬝ᵥ Y) + id (α := NDArray α [m, q]) (D ⬝ᵥ V))) := by
-- proof
  rw [DotAppend.eq.AppendDotS.ndarray (A.hstack B) (C.hstack D) (NDArray.vstack (X.hstack Y) (U.hstack V))]
  simp only [id]
  rw [DotHstack.eq.AddDotS.ndarray A B (X.hstack Y) (U.hstack V), DotHstack.eq.AddDotS.ndarray C D (X.hstack Y) (U.hstack V)]
  rw [Dot_Hstack.eq.HstackDotS.ndarray A X Y, Dot_Hstack.eq.HstackDotS.ndarray B U V, Dot_Hstack.eq.HstackDotS.ndarray C X Y, Dot_Hstack.eq.HstackDotS.ndarray D U V]
  have hAdd0 := AddHstackS.eq.HstackAddS.ndarray (id (α := NDArray α [n, p]) (A ⬝ᵥ X)) (id (α := NDArray α [n, p]) (B ⬝ᵥ U)) (id (α := NDArray α [n, q]) (A ⬝ᵥ Y)) (id (α := NDArray α [n, q]) (B ⬝ᵥ V))
  have hAdd1 := AddHstackS.eq.HstackAddS.ndarray (id (α := NDArray α [m, p]) (C ⬝ᵥ X)) (id (α := NDArray α [m, p]) (D ⬝ᵥ U)) (id (α := NDArray α [m, q]) (C ⬝ᵥ Y)) (id (α := NDArray α [m, q]) (D ⬝ᵥ V))
  grind


-- created on 2020-08-18
-- updated on 2026-12-30
