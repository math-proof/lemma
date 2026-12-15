import Lemma.List.EraseIdxAppend.eq.Append_EraseIdx.of.LeLength
import Def.Data.Tensor.Unsqueeze
import Def.Data.Tensor.Repeat
import Notation.Data.Tensor.Permute
import Lemma.Tensor.MapCast.as.MapBFn.of.Eq
import Lemma.Tensor.RepeatBFn.eq.BFnRepeat
import Lemma.Tensor.UnsqueezeBFn.eq.BFnUnsqueeze
import Def.Data.Tensor.Bmm
import Def.Data.Tensor.Sum
open List Tensor


/-- `bmm` commutes with a pointwise scalar binary operator `f`. -/
@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
  {f : α → α → α}
-- given
  (h_mul : ∀ {s : List ℕ} (X C : Tensor α s) (B : Tensor α []),
    X.map (f · B.data[0]) * C = (X * C).map (f · B.data[0]))
  (h_sum : ∀ {s : List ℕ} (X : Tensor α s) (B : Tensor α []) (dim : ℕ),
    (X.map (f · B.data[0])).sum dim = (X.sum dim).map (f · B.data[0]))
  (A : Tensor α (bz ++ [m, k]))
  (C : Tensor α (bz ++ [k, n]))
  (B : Tensor α []) :
-- imply
  (A.map (f · B.data[0])).bmm C = (A.bmm C).map (f · B.data[0]) := by
-- proof
  let F {s} (X : Tensor α s) : Tensor α s := X.map (f · B.data[0])
  let A_f0 : Tensor α (bz ++ [m, 1, k]) :=
    cast (congrArg (Tensor α) (by simp [InsertIdxAppend.eq.Append_InsertIdx])) ((F A).unsqueeze (bz.length + 1))
  let A0 : Tensor α (bz ++ [m, 1, k]) :=
    cast (congrArg (Tensor α) (by simp [InsertIdxAppend.eq.Append_InsertIdx])) (A.unsqueeze (bz.length + 1))
  have h0 : A_f0 = F A0 := by
    simp only [A_f0, A0]
    rw [UnsqueezeBFn.eq.BFnUnsqueeze]
    apply Cast_MapBFn.eq.MapCast.of.Eq
    simp [InsertIdxAppend.eq.Append_InsertIdx]
  let A_f : Tensor α (bz ++ [m, n, k]) :=
    cast (congrArg (Tensor α) (by simp)) (A_f0.repeat ⟨bz.length + 1, by grind⟩ n)
  let A' : Tensor α (bz ++ [m, n, k]) :=
    cast (congrArg (Tensor α) (by simp)) (A0.repeat ⟨bz.length + 1, by grind⟩ n)
  have hCT : (bz ++ [k, n]).swap ((bz ++ [k, n]).length - 2) ((bz ++ [k, n]).length - 1) = bz ++ [n, k] := by
    rw [SwapAppend.eq.Append_Swap.of.LeLength.LeLength (by simp) (by simp)]
    simp
  let CT : Tensor α (bz ++ [n, k]) := cast (congrArg (Tensor α) hCT) Cᵀ
  have hC0 : (bz ++ [n, k]).insertIdx bz.length 1 = bz ++ [1, n, k] := by
    rw [InsertIdxAppend.eq.Append_InsertIdx.of.LeLength (by simp)]
    simp
  let C0 : Tensor α (bz ++ [1, n, k]) :=
    cast (congrArg (Tensor α) hC0) (CT.unsqueeze bz.length)
  let C' : Tensor α (bz ++ [m, n, k]) :=
    cast (congrArg (Tensor α) (by simp)) (C0.repeat ⟨bz.length, by grind⟩ m)
  have hA : A_f = F A' := by
    simp only [A_f, A']
    rw [h0, RepeatBFn.eq.BFnRepeat]
    apply Cast_MapBFn.eq.MapCast.of.Eq
    simp
  have hsum : (A_f * C').sum (bz.length + 2) = F ((A' * C').sum (bz.length + 2)) := by
    rw [hA, h_mul, h_sum]
  have hs : (bz ++ [m, n, k]).eraseIdx (bz.length + 2) = bz ++ [m, n] := by
    simp [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength]
  have hL : (F A).bmm C = cast (congrArg (Tensor α) hs) ((A_f * C').sum (bz.length + 2)) := by
    simp [Tensor.bmm, A_f, A_f0, C', C0, CT, hCT, hC0]
  have hR : A.bmm C = cast (congrArg (Tensor α) hs) ((A' * C').sum (bz.length + 2)) := by
    simp [Tensor.bmm, A', A0, C', C0, CT]
  rw [hL, hR, hsum]
  apply Cast_MapBFn.eq.MapCast.of.Eq
  assumption

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
  {f : α → α → α}
-- given
  (h_mul : ∀ {s : List ℕ} (X C : NDArray α s) (B : NDArray α []),
    X.map (f · B.data[0]) * C = (X * C).map (f · B.data[0]))
  (h_sum : ∀ {s : List ℕ} (X : NDArray α s) (B : NDArray α []) (dim : ℕ),
    (X.map (f · B.data[0])).sum dim = (X.sum dim).map (f · B.data[0]))
  (A : NDArray α (bz ++ [m, k]))
  (C : NDArray α (bz ++ [k, n]))
  (B : NDArray α []) :
-- imply
  (A.map (f · B.data[0])).bmm C = (A.bmm C).map (f · B.data[0]) := by
-- proof
  let F {s} (X : NDArray α s) : NDArray α s := X.map (f · B.data[0])
  let A_f0 : NDArray α (bz ++ [m, 1, k]) :=
    cast (congrArg (NDArray α) (by simp [InsertIdxAppend.eq.Append_InsertIdx])) ((F A).unsqueeze (bz.length + 1))
  let A0 : NDArray α (bz ++ [m, 1, k]) :=
    cast (congrArg (NDArray α) (by simp [InsertIdxAppend.eq.Append_InsertIdx])) (A.unsqueeze (bz.length + 1))
  have h0 : A_f0 = F A0 := by
    simp only [A_f0, A0, F]
    change cast _ ((A.map (f · (B.data ⟨0, by simp⟩))).unsqueeze _) =
      NDArray.map (f · (B.data ⟨0, by simp⟩))
        (cast _ (A.unsqueeze _) : NDArray α (bz ++ [m, 1, k]))
    rw [UnsqueezeBFn.eq.BFnUnsqueeze.ndarray]
    apply Cast_MapBFn.eq.MapCast.of.Eq.ndarray
    simp [InsertIdxAppend.eq.Append_InsertIdx]
  let A_f : NDArray α (bz ++ [m, n, k]) :=
    cast (congrArg (NDArray α) (by simp)) (A_f0.repeat ⟨bz.length + 1, by grind⟩ n)
  let A' : NDArray α (bz ++ [m, n, k]) :=
    cast (congrArg (NDArray α) (by simp)) (A0.repeat ⟨bz.length + 1, by grind⟩ n)
  have hCT_nd : (bz ++ [k, n]).swap ((bz ++ [k, n]).length - 2) ((bz ++ [k, n]).length - 1) = bz ++ [n, k] := by
    rw [SwapAppend.eq.Append_Swap.of.LeLength.LeLength (by simp) (by simp)]
    simp
  let CT : NDArray α (bz ++ [n, k]) := cast (congrArg (NDArray α) hCT_nd) C.T
  have hC0_nd : (bz ++ [n, k]).insertIdx bz.length 1 = bz ++ [1, n, k] := by
    rw [InsertIdxAppend.eq.Append_InsertIdx.of.LeLength (by simp)]
    simp
  let C0 : NDArray α (bz ++ [1, n, k]) :=
    cast (congrArg (NDArray α) hC0_nd) (CT.unsqueeze bz.length)
  let C' : NDArray α (bz ++ [m, n, k]) :=
    cast (congrArg (NDArray α) (by simp)) (C0.repeat ⟨bz.length, by grind⟩ m)
  have hA : A_f = F A' := by
    simp only [A_f, A', F]
    rw [h0]
    change cast _ ((A0.map (f · (B.data ⟨0, by simp⟩))).repeat _ n) =
      NDArray.map (f · (B.data ⟨0, by simp⟩))
        (cast _ (A0.repeat _ n) : NDArray α (bz ++ [m, n, k]))
    rw [RepeatBFn.eq.BFnRepeat.ndarray]
    apply Cast_MapBFn.eq.MapCast.of.Eq.ndarray
    simp
  have hsum : (A_f * C').sum (bz.length + 2) = F ((A' * C').sum (bz.length + 2)) := by
    rw [hA, h_mul, h_sum]
  have hs : (bz ++ [m, n, k]).eraseIdx (bz.length + 2) = bz ++ [m, n] := by
    simp [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength]
  have hL : (F A).bmm C = cast (congrArg (NDArray α) hs) ((A_f * C').sum (bz.length + 2)) := by
    simp [NDArray.bmm, A_f, A_f0, C', C0, CT, hCT_nd, hC0_nd]
  have hR : A.bmm C = cast (congrArg (NDArray α) hs) ((A' * C').sum (bz.length + 2)) := by
    simp [NDArray.bmm, A', A0, C', C0, CT]
  rw [hL, hR, hsum]
  apply Cast_MapBFn.eq.MapCast.of.Eq.ndarray
  assumption


-- created on 2026-08-15
-- updated on 2026-12-15
