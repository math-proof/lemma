import Lemma.Tensor.DotHstack.eq.AddDotS
import Lemma.Tensor.DotAppend.eq.AppendDotS
open Tensor


/--
2×1 block matrix times a split vector.
-/
@[path]
private lemma main
  [Mul α] [AddCommMonoid α]
-- given
  (A : Tensor α [n, k])
  (B : Tensor α [n, l])
  (C : Tensor α [m, k])
  (D : Tensor α [m, l])
  (x : Tensor α [k])
  (y : Tensor α [l]) :
-- imply
  (Tensor.vstack (A.hstack B) (C.hstack D)) ⬝ᵥ (Tensor.vstack x y) = Tensor.vstack (id (α := Tensor α [n]) (A ⬝ᵥ x) + id (α := Tensor α [n]) (B ⬝ᵥ y)) ((id (α := Tensor α [m]) (C ⬝ᵥ x) + id (α := Tensor α [m]) (D ⬝ᵥ y))) := by
-- proof
  rw [DotAppend.eq.AppendDotS.mv (A.hstack B) (C.hstack D) (Tensor.vstack x y)]
  have h0 := DotHstack.eq.AddDotS.mv A B x y
  have h1 := DotHstack.eq.AddDotS.mv C D x y
  simp only [id] at h0 h1 ⊢
  rw [h0, h1]

@[path]
private lemma ndarray
  [Mul α] [AddCommMonoid α]
-- given
  (A : NDArray α [n, k])
  (B : NDArray α [n, l])
  (C : NDArray α [m, k])
  (D : NDArray α [m, l])
  (x : NDArray α [k])
  (y : NDArray α [l]) :
-- imply
  (NDArray.vstack (A.hstack B) (C.hstack D)) ⬝ᵥ (NDArray.vstack x y) = NDArray.vstack (id (α := NDArray α [n]) (A ⬝ᵥ x) + id (α := NDArray α [n]) (B ⬝ᵥ y)) ((id (α := NDArray α [m]) (C ⬝ᵥ x) + id (α := NDArray α [m]) (D ⬝ᵥ y))) := by
-- proof
  rw [DotAppend.eq.AppendDotS.ndarray_mv (A.hstack B) (C.hstack D) (NDArray.vstack x y)]
  have h0 := DotHstack.eq.AddDotS.ndarray_mv A B x y
  have h1 := DotHstack.eq.AddDotS.ndarray_mv C D x y
  simp only [id] at h0 h1 ⊢
  rw [h0, h1]


-- created on 2020-08-18
-- updated on 2026-12-30
