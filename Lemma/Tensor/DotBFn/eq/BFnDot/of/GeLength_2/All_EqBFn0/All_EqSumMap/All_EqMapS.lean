import Lemma.Tensor.BmmBFn.eq.BFnBmm
import Lemma.Tensor.Einsum.as.SelectBmm.of.Eq_Get_SubLength.GeLength_2
import Lemma.Tensor.Einsum.as.SelectBmm.of.GeLength_2
import Lemma.Tensor.Einsum.as.SelectBmm.of.GtGet_SubLength.GeLength_2
import Lemma.Tensor.Einsum.as.SelectBmm.of.Gt_Get_SubLength.GeLength_2
import Lemma.Tensor.ResizeBFn.eq.BFnResize
import Lemma.Tensor.SelectBFn.eq.BFnSelect
import Lemma.Vector.SEq.SEq.SEqUFnS
open Bool List Tensor Vector
set_option maxHeartbeats 500000


/-- `dot` commutes with a pointwise scalar binary operator `f` when the right rank is ≥ 2 and the left is a vector. -/
@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
  {f : α → α → α}
-- given
  (h_mul : ∀ {s : List ℕ} (X C : Tensor α s) (B : Tensor α []), X.map (f · B.data[0]) * C = (X * C).map (f · B.data[0]))
  (h_sum : ∀ {s : List ℕ} (X : Tensor α s) (B : Tensor α []) (dim : ℕ), (X.map (f · B.data[0])).sum dim = (X.sum dim).map (f · B.data[0]))
  (h₀ : ∀ b : α, f 0 b = 0)
  (h_s : s'.length ≥ 2)
  (A : Tensor α [n])
  (C : Tensor α s')
  (B : Tensor α []) :
-- imply
  (A.map (f · B.data[0])) ⬝ᵥ C = (A ⬝ᵥ C).map (f · B.data[0]) := by
-- proof
  let F {s} (X : Tensor α s) : Tensor α s := X.map (f · B.data[0])
  simp only [Dot.dot]
  if h_eq : n = s'[s'.length - 2] then
    have hE := Einsum.as.SelectBmm.of.Eq_Get_SubLength.GeLength_2 h_s h_eq A C
    have hEf := Einsum.as.SelectBmm.of.Eq_Get_SubLength.GeLength_2 h_s h_eq (F A) C
    apply Bool.Eq.of.SEq
    let batch := s'.take (s'.length - 2)
    let k := s'[s'.length - 1]
    have heq : s' = batch ++ [n, k] := by
      simp only [batch, k]
      rw [h_eq]
      exact (EqAppendTake__ListGet.of.GeLength_2 h_s).symm
    let Y' : Tensor α (batch ++ [n, k]) :=
      cast (congrArg (Tensor α) heq) C
    let X' := A.reshape (batch ++ [1, n]) (by simp)
    let Af := (F A).reshape (batch ++ [1, n]) (by simp)
    have hbmm : Af.bmm Y' = F (X'.bmm Y') := by
      simp [Af]
      rw [ReshapeBFn.eq.BFnReshape.of.Dvd]
      apply BmmBFn.eq.BFnBmm (f := f) h_mul h_sum
    have hsel : (Af.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩ =
        F ((X'.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩) := by
      rw [hbmm]
      apply SelectBFn.eq.BFnSelect
    have hL : (F A).einsum C ≃ (Af.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩ := by
      refine hEf.trans ?_
      simp only [Af, Y', batch, k, F]
      rfl
    have hR : A.einsum C ≃ (X'.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩ := by
      refine hE.trans ?_
      simp only [X', Y', batch, k]
      rfl
    refine hL.trans (Bool.SEq.of.Eq hsel) |>.trans
      (SEq.SEq.SEqUFnS hR (fun t : Tensor α _ => F t)).symm
  else if hgt : n > s'[s'.length - 2] then
    have hE := Einsum.as.SelectBmm.of.Gt_Get_SubLength.GeLength_2 h_s hgt A C
    have hEf := Einsum.as.SelectBmm.of.Gt_Get_SubLength.GeLength_2 h_s hgt (F A) C
    apply Bool.Eq.of.SEq
    let batch := s'.take (s'.length - 2)
    let n₀ := s'[s'.length - 2]
    let k' := s'[s'.length - 1]
    let Y0 : Tensor α (batch ++ [n₀, k']) :=
      cast (congrArg (Tensor α) (EqAppendTake__ListGet.of.GeLength_2 h_s).symm) C
    let Y' : Tensor α (batch ++ [n, k']) :=
      cast (by simp) (Y0.resize ⟨batch.length, by grind⟩ n)
    let X' := A.reshape (batch ++ [1, n]) (by simp)
    let Af := (F A).reshape (batch ++ [1, n]) (by simp)
    have hbmm : Af.bmm Y' = F (X'.bmm Y') := by
      simp [Af]
      rw [ReshapeBFn.eq.BFnReshape.of.Dvd]
      apply BmmBFn.eq.BFnBmm (f := f) h_mul h_sum
    have hsel : (Af.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩ =
        F ((X'.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩) := by
      rw [hbmm]
      apply SelectBFn.eq.BFnSelect
    have hL : (F A).einsum C ≃ (Af.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩ := by
      refine hEf.trans ?_
      simp only [Af, Y', Y0, batch, n₀, k', F]
      rfl
    have hR : A.einsum C ≃ (X'.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩ := by
      refine hE.trans ?_
      simp only [X', Y', Y0, batch, n₀, k']
      rfl
    refine hL.trans (Bool.SEq.of.Eq hsel) |>.trans
      (SEq.SEq.SEqUFnS hR (fun t : Tensor α _ => F t)).symm
  else
    have hlt := Nat.lt_of_le_of_ne (le_of_not_gt hgt) h_eq
    have hE := Einsum.as.SelectBmm.of.GtGet_SubLength.GeLength_2 h_s hlt A C
    have hEf := Einsum.as.SelectBmm.of.GtGet_SubLength.GeLength_2 h_s hlt (F A) C
    apply Bool.Eq.of.SEq
    let batch := s'.take (s'.length - 2)
    let n₀ := s'[s'.length - 2]
    let k' := s'[s'.length - 1]
    have heq : s' = batch ++ [n₀, k'] := by
      simp only [batch, n₀, k']
      exact (EqAppendTake__ListGet.of.GeLength_2 h_s).symm
    let Y' : Tensor α (batch ++ [n₀, k']) :=
      cast (congrArg (Tensor α) heq) C
    let A_r : Tensor α [n₀] := cast (by simp) (A.resize ⟨0, by grind⟩ n₀)
    let Af_r : Tensor α [n₀] := cast (by simp) ((F A).resize ⟨0, by grind⟩ n₀)
    have hr : Af_r = F A_r := by
      simp only [Af_r, A_r]
      rw [ResizeBFn.eq.BFnResize h₀ A B ⟨0, by grind⟩ n₀]
      exact Cast_MapBFn.eq.MapCast.of.Eq (f := f) (by simp) _ B
    let X' := A_r.reshape (batch ++ [1, n₀]) (by simp)
    let Af := Af_r.reshape (batch ++ [1, n₀]) (by simp)
    have hx : Af = F X' := by
      simp only [Af, X', hr]
      apply ReshapeBFn.eq.BFnReshape.of.Dvd
    have hbmm : Af.bmm Y' = F (X'.bmm Y') := by
      rw [hx]
      apply BmmBFn.eq.BFnBmm (f := f) h_mul h_sum
    have hsel : (Af.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩ =
        F ((X'.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩) := by
      rw [hbmm]
      apply SelectBFn.eq.BFnSelect
    have hL : (F A).einsum C ≃ (Af.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩ := by
      refine hEf.trans ?_
      simp only [Af, Y', Af_r, batch, n₀, k', F]
      rfl
    have hR : A.einsum C ≃ (X'.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩ := by
      refine hE.trans ?_
      simp only [X', Y', A_r, batch, n₀, k']
      rfl
    refine hL.trans (Bool.SEq.of.Eq hsel) |>.trans
      (SEq.SEq.SEqUFnS hR (fun t : Tensor α _ => F t)).symm

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
  {f : α → α → α}
-- given
  (h_mul : ∀ {s : List ℕ} (X C : NDArray α s) (B : NDArray α []), X.map (f · B.data[0]) * C = (X * C).map (f · B.data[0]))
  (h_sum : ∀ {s : List ℕ} (X : NDArray α s) (B : NDArray α []) (dim : ℕ), (X.map (f · B.data[0])).sum dim = (X.sum dim).map (f · B.data[0]))
  (h₀ : ∀ b : α, f 0 b = 0)
  (h_s : s'.length ≥ 2)
  (A : NDArray α [n])
  (C : NDArray α s')
  (B : NDArray α []) :
-- imply
  (A.map (f · B.data[0])) ⬝ᵥ C = (A ⬝ᵥ C).map (f · B.data[0]) := by
-- proof
  let F {s} (X : NDArray α s) : NDArray α s := X.map (f · B.data[0])
  simp only [Dot.dot]
  if h_eq : n = s'[s'.length - 2] then
    have hE := Einsum.as.SelectBmm.of.Eq_Get_SubLength.GeLength_2.ndarray h_s h_eq A C
    have hEf := Einsum.as.SelectBmm.of.Eq_Get_SubLength.GeLength_2.ndarray h_s h_eq (F A) C
    apply Bool.Eq.of.SEq
    let batch := s'.take (s'.length - 2)
    let k := s'[s'.length - 1]
    have heq : s' = batch ++ [n, k] := by
      simp only [batch, k]
      rw [h_eq]
      exact (EqAppendTake__ListGet.of.GeLength_2 h_s).symm
    let Y' : NDArray α (batch ++ [n, k]) :=
      cast (congrArg (NDArray α) heq) C
    let X' := A.reshape (batch ++ [1, n]) (by simp)
    let Af := (F A).reshape (batch ++ [1, n]) (by simp)
    have hx : Af = F X' := by
      simp only [Af, X']
      apply ReshapeBFn.eq.BFnReshape.of.Dvd.ndarray (f := f) (B := B)
    have hbmm : Af.bmm Y' = F (X'.bmm Y') := by
      rw [hx]
      apply BmmBFn.eq.BFnBmm.ndarray (f := f) h_mul h_sum
    have hsel : (Af.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩ =
        F ((X'.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩) := by
      rw [hbmm]
      apply SelectBFn.eq.BFnSelect.ndarray
    have hL : (F A).einsum C ≃ (Af.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩ := by
      refine hEf.trans ?_
      simp only [Af, Y', batch, k, F]
      rfl
    have hR : A.einsum C ≃ (X'.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩ := by
      refine hE.trans ?_
      simp only [X', Y', batch, k]
      rfl
    refine hL.trans (Bool.SEq.of.Eq hsel) |>.trans
      (SEq.SEq.SEqUFnS hR (fun t : NDArray α _ => F t)).symm
  else if hgt : n > s'[s'.length - 2] then
    have hE := Einsum.as.SelectBmm.of.Gt_Get_SubLength.GeLength_2.ndarray h_s hgt A C
    have hEf := Einsum.as.SelectBmm.of.Gt_Get_SubLength.GeLength_2.ndarray h_s hgt (F A) C
    apply Bool.Eq.of.SEq
    let batch := s'.take (s'.length - 2)
    let n₀ := s'[s'.length - 2]
    let k' := s'[s'.length - 1]
    let Y0 : NDArray α (batch ++ [n₀, k']) :=
      cast (congrArg (NDArray α) (EqAppendTake__ListGet.of.GeLength_2 h_s).symm) C
    let Y' : NDArray α (batch ++ [n, k']) :=
      cast (by simp) (Y0.resize ⟨batch.length, by grind⟩ n)
    let X' := A.reshape (batch ++ [1, n]) (by simp)
    let Af := (F A).reshape (batch ++ [1, n]) (by simp)
    have hx : Af = F X' := by
      simp only [Af, X']
      apply ReshapeBFn.eq.BFnReshape.of.Dvd.ndarray (f := f) (B := B)
    have hbmm : Af.bmm Y' = F (X'.bmm Y') := by
      rw [hx]
      apply BmmBFn.eq.BFnBmm.ndarray (f := f) h_mul h_sum
    have hsel : (Af.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩ =
        F ((X'.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩) := by
      rw [hbmm]
      apply SelectBFn.eq.BFnSelect.ndarray
    have hL : (F A).einsum C ≃ (Af.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩ := by
      refine hEf.trans ?_
      simp only [Af, Y', Y0, batch, n₀, k', F]
      rfl
    have hR : A.einsum C ≃ (X'.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩ := by
      refine hE.trans ?_
      simp only [X', Y', Y0, batch, n₀, k']
      rfl
    refine hL.trans (Bool.SEq.of.Eq hsel) |>.trans
      (SEq.SEq.SEqUFnS hR (fun t : NDArray α _ => F t)).symm
  else
    have hlt := Nat.lt_of_le_of_ne (le_of_not_gt hgt) h_eq
    have hE := Einsum.as.SelectBmm.of.GtGet_SubLength.GeLength_2.ndarray h_s hlt A C
    have hEf := Einsum.as.SelectBmm.of.GtGet_SubLength.GeLength_2.ndarray h_s hlt (F A) C
    apply Bool.Eq.of.SEq
    let batch := s'.take (s'.length - 2)
    let n₀ := s'[s'.length - 2]
    let k' := s'[s'.length - 1]
    have heq : s' = batch ++ [n₀, k'] := by
      simp only [batch, n₀, k']
      exact (EqAppendTake__ListGet.of.GeLength_2 h_s).symm
    let Y' : NDArray α (batch ++ [n₀, k']) :=
      cast (congrArg (NDArray α) heq) C
    let A_r : NDArray α [n₀] := cast (by simp) (A.resize ⟨0, by grind⟩ n₀)
    let Af_r : NDArray α [n₀] := cast (by simp) ((F A).resize ⟨0, by grind⟩ n₀)
    have hr : Af_r = F A_r := by
      simp only [Af_r, A_r]
      rw [ResizeBFn.eq.BFnResize.ndarray h₀ A B ⟨0, by grind⟩ n₀]
      exact Cast_MapBFn.eq.MapCast.of.Eq.ndarray (f := f) (by simp) _ B
    let X' := A_r.reshape (batch ++ [1, n₀]) (by simp)
    let Af := Af_r.reshape (batch ++ [1, n₀]) (by simp)
    have hx : Af = F X' := by
      simp only [Af, X', hr]
      apply ReshapeBFn.eq.BFnReshape.of.Dvd.ndarray
    have hbmm : Af.bmm Y' = F (X'.bmm Y') := by
      rw [hx]
      apply BmmBFn.eq.BFnBmm.ndarray (f := f) h_mul h_sum
    have hsel : (Af.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩ =
        F ((X'.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩) := by
      rw [hbmm]
      apply SelectBFn.eq.BFnSelect.ndarray
    have hL : (F A).einsum C ≃ (Af.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩ := by
      refine hEf.trans ?_
      simp only [Af, Y', Af_r, batch, n₀, k', F]
      rfl
    have hR : A.einsum C ≃ (X'.bmm Y').select ⟨s'.length - 2, by simp [batch]⟩ ⟨0, by grind⟩ := by
      refine hE.trans ?_
      simp only [X', Y', A_r, batch, n₀, k']
      rfl
    refine hL.trans (Bool.SEq.of.Eq hsel) |>.trans
      (SEq.SEq.SEqUFnS hR (fun t : NDArray α _ => F t)).symm

/-- `dot` commutes with a pointwise scalar binary operator `f` when the left rank is ≥ 2 and the right is a vector. -/
@[path]
private lemma left
  [Mul α] [Add α] [Zero α]
  {f : α → α → α}
-- given
  (h_mul : ∀ {s : List ℕ} (X C : Tensor α s) (B : Tensor α []), X.map (f · B.data[0]) * C = (X * C).map (f · B.data[0]))
  (h_sum : ∀ {s : List ℕ} (X : Tensor α s) (B : Tensor α []) (dim : ℕ), (X.map (f · B.data[0])).sum dim = (X.sum dim).map (f · B.data[0]))
  (h₀ : ∀ b : α, f 0 b = 0)
  (h_s : s.length ≥ 2)
  (A : Tensor α s)
  (C : Tensor α [n'])
  (B : Tensor α []) :
-- imply
  (A.map (f · B.data[0])) ⬝ᵥ C = (A ⬝ᵥ C).map (f · B.data[0]) := by
-- proof
  let F {s} (X : Tensor α s) : Tensor α s := X.map (f · B.data[0])
  simp only [Dot.dot]
  have hE := Einsum.as.SelectBmm.of.GeLength_2 h_s A C
  have hEf := Einsum.as.SelectBmm.of.GeLength_2 h_s (F A) C
  apply Bool.Eq.of.SEq
  let batch := s.take (s.length - 2)
  let k := s[s.length - 2]
  let n := s[s.length - 1]
  let K := n ⊔ n'
  let X0 : Tensor α (batch ++ [k, n]) :=
    cast (congrArg (Tensor α) (EqAppendTake__ListGet.of.GeLength_2 h_s).symm) A
  let Af0 : Tensor α (batch ++ [k, n]) :=
    cast (congrArg (Tensor α) (EqAppendTake__ListGet.of.GeLength_2 h_s).symm) (F A)
  have hx0 : Af0 = F X0 :=
    Cast_MapBFn.eq.MapCast.of.Eq (f := f)
      (EqAppendTake__ListGet.of.GeLength_2 h_s).symm A B
  let X : Tensor α (batch ++ [k, K]) :=
    cast (by simp) (X0.resize ⟨batch.length + 1, by grind⟩ K)
  let Af : Tensor α (batch ++ [k, K]) :=
    cast (by simp) (Af0.resize ⟨batch.length + 1, by grind⟩ K)
  have hX : Af = F X := by
    simp only [X, Af, hx0]
    rw [ResizeBFn.eq.BFnResize h₀ X0 B ⟨batch.length + 1, by grind⟩ K]
    exact Cast_MapBFn.eq.MapCast.of.Eq (f := f) (by simp) _ B
  let Cr : Tensor α [K] := C.resize ⟨0, by grind⟩ K
  let Y' := Cr.reshape (batch ++ [K, 1]) (by simp)
  have hbmm : Af.bmm Y' = F (X.bmm Y') := by
    rw [hX]
    apply BmmBFn.eq.BFnBmm (f := f) h_mul h_sum
  have hsel : (Af.bmm Y').select ⟨s.length - 1, by simp [batch]; omega⟩ ⟨0, by grind⟩ =
      F ((X.bmm Y').select ⟨s.length - 1, by simp [batch]; omega⟩ ⟨0, by grind⟩) := by
    rw [hbmm]
    apply SelectBFn.eq.BFnSelect
  have hL : (F A).einsum C ≃ (Af.bmm Y').select ⟨s.length - 1, by simp [batch]; omega⟩ ⟨0, by grind⟩ := by
    refine hEf.trans ?_
    simp only [Af, Af0, Y', Cr, batch, k, n, K, F]
    rfl
  have hR : A.einsum C ≃ (X.bmm Y').select ⟨s.length - 1, by simp [batch]; omega⟩ ⟨0, by grind⟩ := by
    refine hE.trans ?_
    simp only [X, X0, Y', Cr, batch, k, n, K]
    rfl
  refine hL.trans (Bool.SEq.of.Eq hsel) |>.trans
    (SEq.SEq.SEqUFnS hR (fun t : Tensor α _ => F t)).symm

@[path]
private lemma ndarray_left
  [Mul α] [Add α] [Zero α]
  {f : α → α → α}
-- given
  (h_mul : ∀ {s : List ℕ} (X C : NDArray α s) (B : NDArray α []), X.map (f · B.data[0]) * C = (X * C).map (f · B.data[0]))
  (h_sum : ∀ {s : List ℕ} (X : NDArray α s) (B : NDArray α []) (dim : ℕ), (X.map (f · B.data[0])).sum dim = (X.sum dim).map (f · B.data[0]))
  (h₀ : ∀ b : α, f 0 b = 0)
  (h_s : s.length ≥ 2)
  (A : NDArray α s)
  (C : NDArray α [n'])
  (B : NDArray α []) :
-- imply
  (A.map (f · B.data[0])) ⬝ᵥ C = (A ⬝ᵥ C).map (f · B.data[0]) := by
-- proof
  let F {s} (X : NDArray α s) : NDArray α s := X.map (f · B.data[0])
  simp only [Dot.dot]
  have hE := Einsum.as.SelectBmm.of.GeLength_2.ndarray h_s A C
  have hEf := Einsum.as.SelectBmm.of.GeLength_2.ndarray h_s (F A) C
  apply Bool.Eq.of.SEq
  let batch := s.take (s.length - 2)
  let k := s[s.length - 2]
  let n := s[s.length - 1]
  let K := n ⊔ n'
  let X0 : NDArray α (batch ++ [k, n]) :=
    cast (congrArg (NDArray α) (EqAppendTake__ListGet.of.GeLength_2 h_s).symm) A
  let Af0 : NDArray α (batch ++ [k, n]) :=
    cast (congrArg (NDArray α) (EqAppendTake__ListGet.of.GeLength_2 h_s).symm) (F A)
  have hx0 : Af0 = F X0 :=
    Cast_MapBFn.eq.MapCast.of.Eq.ndarray (f := f)
      (EqAppendTake__ListGet.of.GeLength_2 h_s).symm A B
  let X : NDArray α (batch ++ [k, K]) :=
    cast (by simp) (X0.resize ⟨batch.length + 1, by grind⟩ K)
  let Af : NDArray α (batch ++ [k, K]) :=
    cast (by simp) (Af0.resize ⟨batch.length + 1, by grind⟩ K)
  have hX : Af = F X := by
    simp only [X, Af, hx0]
    rw [ResizeBFn.eq.BFnResize.ndarray h₀ X0 B ⟨batch.length + 1, by grind⟩ K]
    exact Cast_MapBFn.eq.MapCast.of.Eq.ndarray (f := f) (by simp) _ B
  let Cr : NDArray α [K] := C.resize ⟨0, by grind⟩ K
  let Y' := Cr.reshape (batch ++ [K, 1]) (by simp)
  have hbmm : Af.bmm Y' = F (X.bmm Y') := by
    rw [hX]
    apply BmmBFn.eq.BFnBmm.ndarray (f := f) h_mul h_sum
  have hsel : (Af.bmm Y').select ⟨s.length - 1, by simp [batch]; omega⟩ ⟨0, by grind⟩ =
      F ((X.bmm Y').select ⟨s.length - 1, by simp [batch]; omega⟩ ⟨0, by grind⟩) := by
    rw [hbmm]
    apply SelectBFn.eq.BFnSelect.ndarray
  have hL : (F A).einsum C ≃ (Af.bmm Y').select ⟨s.length - 1, by simp [batch]; omega⟩ ⟨0, by grind⟩ := by
    refine hEf.trans ?_
    simp only [Af, Af0, Y', Cr, batch, k, n, K, F]
    rfl
  have hR : A.einsum C ≃ (X.bmm Y').select ⟨s.length - 1, by simp [batch]; omega⟩ ⟨0, by grind⟩ := by
    refine hE.trans ?_
    simp only [X, X0, Y', Cr, batch, k, n, K]
    rfl
  refine hL.trans (Bool.SEq.of.Eq hsel) |>.trans
    (SEq.SEq.SEqUFnS hR (fun t : NDArray α _ => F t)).symm


-- created on 2026-08-15
-- updated on 2026-12-25
