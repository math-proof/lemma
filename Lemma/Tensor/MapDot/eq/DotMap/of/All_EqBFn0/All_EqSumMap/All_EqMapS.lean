import Lemma.Tensor.Dot.eq.SumMul
import Lemma.Tensor.Einsum.eq.SumMulDataS
import Lemma.Tensor.MapCast.as.MapBFn.of.Eq
import Lemma.Tensor.RepeatBFn.eq.BFnRepeat
import Lemma.Tensor.ResizeBFn.eq.BFnResize
import Lemma.Tensor.UnsqueezeBFn.eq.BFnUnsqueeze
open Tensor


/-- `dot` of two vectors commutes with a pointwise scalar binary operator `f`. -/
@[path, comm]
private lemma vector
  [Mul α] [Add α] [Zero α]
  {f : α → α → α}
-- given
  (h_mul : ∀ {s : List ℕ} (X C : Tensor α s) (B : Tensor α []), X.map (f · B.data[0]) * C = (X * C).map (f · B.data[0]))
  (h_sum : ∀ {s : List ℕ} (X : Tensor α s) (B : Tensor α []) (dim : ℕ), (X.map (f · B.data[0])).sum dim = (X.sum dim).map (f · B.data[0]))
  (h0 : ∀ b : α, f 0 b = 0)
  (A : Tensor α [n])
  (C : Tensor α [n'])
  (B : Tensor α []) :
-- imply
  (A ⬝ᵥ C).map (f · B.data[0]) = (A.map (f · B.data[0])) ⬝ᵥ C := by
-- proof
  apply Eq.symm
  let K := n ⊔ n'
  let A' : Tensor α [K] := A.resize ⟨0, by grind⟩ K
  let C' : Tensor α [K] := C.resize ⟨0, by grind⟩ K
  let Af' : Tensor α [K] := (A.map (f · B.data[0])).resize ⟨0, by grind⟩ K
  have hr : Af' = A'.map (f · B.data[0]) := by
    simp only [Af', A']
    exact ResizeBFn.eq.BFnResize h0 A B ⟨0, by grind⟩ K
  have hL : (A.map (f · B.data[0])) ⬝ᵥ C = (Af' * C').sum := by
    simp only [Dot.dot]
    simpa [Af', C', K] using Einsum.eq.SumMulDataS.resize (A.map (f · B.data[0])) C
  have hR : A ⬝ᵥ C = (A' * C').sum := by
    simp only [Dot.dot]
    simpa [A', C', K] using Einsum.eq.SumMulDataS.resize A C
  rw [hL, hR, hr, h_mul]
  apply h_sum

@[path, comm]
private lemma ndarray_vector
  [Mul α] [Add α] [Zero α]
  {f : α → α → α}
-- given
  (h_mul : ∀ {s : List ℕ} (X C : NDArray α s) (B : NDArray α []), X.map (f · B.data[0]) * C = (X * C).map (f · B.data[0]))
  (h_sum : ∀ {s : List ℕ} (X : NDArray α s) (B : NDArray α []) (dim : ℕ), (X.map (f · B.data[0])).sum dim = (X.sum dim).map (f · B.data[0]))
  (h₀ : ∀ b : α, f 0 b = 0)
  (A : NDArray α [n])
  (C : NDArray α [n'])
  (B : NDArray α []) :
-- imply
  (A ⬝ᵥ C).map (f · B.data[0]) = (A.map (f · B.data[0])) ⬝ᵥ C := by
-- proof
  apply Eq.symm
  let K := n ⊔ n'
  let A' : NDArray α [K] := A.resize ⟨0, by grind⟩ K
  let C' : NDArray α [K] := C.resize ⟨0, by grind⟩ K
  let Af' : NDArray α [K] := (A.map (f · B.data[0])).resize ⟨0, by grind⟩ K
  have hr : Af' = A'.map (f · B.data[0]) := by
    simp only [Af', A']
    exact ResizeBFn.eq.BFnResize.ndarray h₀ A B ⟨0, by grind⟩ K
  have hL : (A.map (f · B.data[0])) ⬝ᵥ C = (Af' * C').sum := by
    simp [Dot.dot]
    rfl
  have hR : A ⬝ᵥ C = (A' * C').sum := by
    simp [Dot.dot]
    rfl
  rw [hL, hR, hr, h_mul]
  apply h_sum

/-- `dot` of two matrices commutes with a pointwise scalar binary operator `f`. -/
@[path, comm]
private lemma matrix
  [Mul α] [Add α] [Zero α]
  {f : α → α → α}
-- given
  (h_mul : ∀ {s : List ℕ} (X C : Tensor α s) (B : Tensor α []), X.map (f · B.data[0]) * C = (X * C).map (f · B.data[0]))
  (h_sum : ∀ {s : List ℕ} (X : Tensor α s) (B : Tensor α []) (dim : ℕ), (X.map (f · B.data[0])).sum dim = (X.sum dim).map (f · B.data[0]))
  (h0 : ∀ b : α, f 0 b = 0)
  (A : Tensor α [m, k])
  (C : Tensor α [k', n])
  (B : Tensor α []) :
-- imply
  (A ⬝ᵥ C).map (f · B.data[0]) = (A.map (f · B.data[0])) ⬝ᵥ C := by
-- proof
  apply Eq.symm
  let F {s} (X : Tensor α s) : Tensor α s := X.map (f · B.data[0])
  let K := k ⊔ k'
  let A_f_r : Tensor α [m, K] := (F A).resize ⟨1, by grind⟩ K
  let A_r : Tensor α [m, K] := A.resize ⟨1, by grind⟩ K
  have hr : A_f_r = F A_r := by
    simp only [A_f_r, A_r, F]
    exact ResizeBFn.eq.BFnResize h0 A B ⟨1, by grind⟩ K
  let A_f0 : Tensor α [m, 1, K] := A_f_r.unsqueeze 1
  let A0 : Tensor α [m, 1, K] := A_r.unsqueeze 1
  have hu : A_f0 = F A0 := by
    simp only [A_f0, A0, hr]
    apply UnsqueezeBFn.eq.BFnUnsqueeze
  let A_f : Tensor α [m, n, K] :=
    cast (congrArg (Tensor α) (by simp)) (A_f0.repeat ⟨1, by grind⟩ n)
  let A' : Tensor α [m, n, K] :=
    cast (congrArg (Tensor α) (by simp)) (A0.repeat ⟨1, by grind⟩ n)
  let C_r : Tensor α [K, n] := C.resize ⟨0, by grind⟩ K
  let CT : Tensor α [n, K] := C_rᵀ
  let C0 : Tensor α [1, n, K] := CT.unsqueeze 0
  let C' : Tensor α [m, n, K] :=
    cast (congrArg (Tensor α) (by simp)) (C0.repeat ⟨0, by grind⟩ m)
  have hA : A_f = F A' := by
    simp only [A_f, A']
    rw [hu, RepeatBFn.eq.BFnRepeat f A0 B ⟨1, by grind⟩ n]
    apply Cast_MapBFn.eq.MapCast.of.Eq
    simp
  have hL : (F A) ⬝ᵥ C = (A_f * C').sum 2 := by
    simpa [F, A_f, A_f0, A_f_r, C', C0, CT, C_r, K] using Dot.eq.SumMul.resize (F A) C
  have hR : A ⬝ᵥ C = (A' * C').sum 2 := by
    simpa [A', A0, A_r, C', C0, CT, C_r, K] using Dot.eq.SumMul.resize A C
  rw [hL, hR, hA, h_mul, h_sum]
  rfl

@[path, comm]
private lemma ndarray_matrix
  [Mul α] [Add α] [Zero α]
  {f : α → α → α}
-- given
  (h_mul : ∀ {s : List ℕ} (X C : NDArray α s) (B : NDArray α []), X.map (f · B.data[0]) * C = (X * C).map (f · B.data[0]))
  (h_sum : ∀ {s : List ℕ} (X : NDArray α s) (B : NDArray α []) (dim : ℕ), (X.map (f · B.data[0])).sum dim = (X.sum dim).map (f · B.data[0]))
  (h₀ : ∀ b : α, f 0 b = 0)
  (A : NDArray α [m, k])
  (C : NDArray α [k', n])
  (B : NDArray α []) :
-- imply
  (A ⬝ᵥ C).map (f · B.data[0]) = (A.map (f · B.data[0])) ⬝ᵥ C := by
-- proof
  apply Eq.symm
  let F {s} (X : NDArray α s) : NDArray α s := X.map (f · B.data[0])
  let K := k ⊔ k'
  let A_f_r : NDArray α [m, K] := (F A).resize ⟨1, by grind⟩ K
  let A_r : NDArray α [m, K] := A.resize ⟨1, by grind⟩ K
  have hr : A_f_r = F A_r := by
    simp only [A_f_r, A_r, F]
    exact ResizeBFn.eq.BFnResize.ndarray h₀ A B ⟨1, by grind⟩ K
  let A_f0 : NDArray α [m, 1, K] := A_f_r.unsqueeze 1
  let A0 : NDArray α [m, 1, K] := A_r.unsqueeze 1
  have hu : A_f0 = F A0 := by
    simp only [A_f0, A0, hr]
    apply UnsqueezeBFn.eq.BFnUnsqueeze.ndarray
  let A_f : NDArray α [m, n, K] :=
    cast (congrArg (NDArray α) (by simp)) (A_f0.repeat ⟨1, by grind⟩ n)
  let A' : NDArray α [m, n, K] :=
    cast (congrArg (NDArray α) (by simp)) (A0.repeat ⟨1, by grind⟩ n)
  let C_r : NDArray α [K, n] := C.resize ⟨0, by grind⟩ K
  let CT : NDArray α [n, K] := C_r.T
  let C0 : NDArray α [1, n, K] := CT.unsqueeze 0
  let C' : NDArray α [m, n, K] :=
    cast (congrArg (NDArray α) (by simp)) (C0.repeat ⟨0, by grind⟩ m)
  have hA : A_f = F A' := by
    simp only [A_f, A', F]
    rw [hu]
    change cast _ ((A0.map (f · (B.data ⟨0, by simp⟩))).repeat _ n) =
      NDArray.map (f · (B.data ⟨0, by simp⟩))
        (cast _ (A0.repeat _ n) : NDArray α [m, n, K])
    rw [RepeatBFn.eq.BFnRepeat.ndarray]
    apply Cast_MapBFn.eq.MapCast.of.Eq.ndarray
    simp
  have hL : (F A) ⬝ᵥ C = (A_f * C').sum 2 := by
    simpa [F, A_f, A_f0, A_f_r, C', C0, CT, C_r, K] using Dot.eq.SumMul.ndarray_resize (F A) C
  have hR : A ⬝ᵥ C = (A' * C').sum 2 := by
    simpa [A', A0, A_r, C', C0, CT, C_r, K] using Dot.eq.SumMul.ndarray_resize A C
  rw [hL, hR, hA, h_mul, h_sum]
  rfl


-- created on 2026-08-15
-- updated on 2026-12-26
