import Lemma.Tensor.Dot.eq.Stack_Sum_MulGetS
import Lemma.Tensor.GetAdd.eq.AddGetS
import Lemma.Tensor.GetHstack.eq.Get.of.Lt
import Lemma.Tensor.GetHstack.eq.Get_Sub.of.GtAdd.Ge
open Tensor
set_option maxHeartbeats 200000


/--
Matrix–vector product of a column-block hstack with a split vector.
-/
@[path]
private lemma mv
  [Mul α] [AddCommMonoid α]
-- given
  (A : Tensor α [d, n])
  (B : Tensor α [d, m])
  (x : Tensor α [n])
  (y : Tensor α [m]) :
-- imply
  (A.hstack B) ⬝ᵥ (Tensor.vstack x y) = id (α := Tensor α [d]) (A ⬝ᵥ x) + id (α := Tensor α [d]) (B ⬝ᵥ y) := by
-- proof
  change id (α := Tensor α [d]) ((A.hstack B) ⬝ᵥ (Tensor.vstack x y)) = id (α := Tensor α [d]) (A ⬝ᵥ x) + id (α := Tensor α [d]) (B ⬝ᵥ y)
  simp only [id]
  have hAB := Dot.eq.Stack_Sum_MulGetS.mv (A.hstack B) (Tensor.vstack x y)
  have hA := Dot.eq.Stack_Sum_MulGetS.mv A x
  have hB := Dot.eq.Stack_Sum_MulGetS.mv B y
  rw [hAB, hA, hB]
  apply Eq.of.All_EqGetS.fin
  intro i
  have hrow := EqGetStack.fin (fun i : Fin d => ∑ p : Fin (n + m), id (α := Tensor α []) (A.hstack B)[i][p] * id (α := Tensor α []) (Tensor.vstack x y)[p]) i
  rw [hrow]
  have hadd := GetAdd.eq.AddGetS.fin
    ([i < d] ∑ p : Fin n, id (α := Tensor α []) A[i][p] * id (α := Tensor α []) x[p])
    ([i < d] ∑ p : Fin m, id (α := Tensor α []) B[i][p] * id (α := Tensor α []) y[p]) i
  rw [hadd]
  have hsumA := EqGetStack.fin (fun i : Fin d => ∑ p : Fin n, id (α := Tensor α []) A[i][p] * id (α := Tensor α []) x[p]) i
  have hsumB := EqGetStack.fin (fun i : Fin d => ∑ p : Fin m, id (α := Tensor α []) B[i][p] * id (α := Tensor α []) y[p]) i
  rw [hsumA, hsumB]
  let Ai : Tensor α [n] := A[i]
  let Bi : Tensor α [m] := B[i]
  let A' : Tensor α ([d] ++ n :: []) := A
  let B' : Tensor α ([d] ++ m :: []) := B
  have happ := GetAppend.eq.AppendGetS A' B' i
  simp only [id] at happ
  have hsplit : (A.hstack B)[i] = Tensor.vstack Ai Bi := by
    exact happ.trans (by simp [Ai, Bi, A', B', GetElem.getElem])
  change ∑ p : Fin (n + m), id (α := Tensor α []) (A.hstack B)[i][p] * id (α := Tensor α []) (Tensor.vstack x y)[p] = Add.add (∑ p : Fin n, id (α := Tensor α []) Ai[p] * id (α := Tensor α []) x[p]) (∑ p : Fin m, id (α := Tensor α []) Bi[p] * id (α := Tensor α []) y[p])
  rw [hsplit]
  let f (p : Fin (n + m)) : Tensor α [] := id (α := Tensor α []) (Tensor.vstack Ai Bi)[p] * id (α := Tensor α []) (Tensor.vstack x y)[p]
  have hsum := Fintype.sum_equiv finSumFinEquiv (fun s : Fin n ⊕ Fin m => f (finSumFinEquiv s)) f (fun _ => rfl)
  have hsum_split : ∑ p : Fin (n + m), f p = Add.add (∑ p : Fin n, f (finSumFinEquiv (Sum.inl p))) (∑ p : Fin m, f (finSumFinEquiv (Sum.inr p))) := by
    rw [← hsum, Fintype.sum_sum_type]
    rfl
  refine Eq.trans hsum_split ?_
  refine congrArg₂ Add.add ?_ ?_
  ·
    apply Finset.sum_congr rfl
    intro p _
    simp only [f, id, finSumFinEquiv_apply_left]
    have hX' : (Tensor.vstack Ai Bi)[Fin.castAdd m p] = Ai[p] := by
      have h := GetAppend.eq.Get.fin Ai Bi p
      simp [GetElem.getElem, Fin.castAdd] at h ⊢
      rw [h]
      exact congrArg Ai.get (Eq.symm (Fin.eta p p.isLt))
    have hx' : (Tensor.vstack x y)[Fin.castAdd m p] = x[p] := by
      have h := GetAppend.eq.Get.fin x y p
      simp [GetElem.getElem, Fin.castAdd] at h ⊢
      rw [h]
      exact congrArg x.get (Eq.symm (Fin.eta p p.isLt))
    rw [hX', hx']
  ·
    apply Finset.sum_congr rfl
    intro p _
    simp only [f, id, finSumFinEquiv_apply_right]
    have hY' : (Tensor.vstack Ai Bi)[Fin.natAdd n p] = Bi[p] := by
      have h := GetAppend.eq.Get_Sub.of.GtAdd.Ge
        (i := n + (p : ℕ))
        (h₀ := Nat.le_add_right n p)
        (h₁ := Nat.add_lt_add_left p.isLt n) Ai Bi
      simp [GetElem.getElem, Fin.natAdd] at h ⊢
      exact h
    have hy' : (Tensor.vstack x y)[Fin.natAdd n p] = y[p] := by
      have h := GetAppend.eq.Get_Sub.of.GtAdd.Ge
        (i := n + (p : ℕ))
        (h₀ := Nat.le_add_right n p)
        (h₁ := Nat.add_lt_add_left p.isLt n) x y
      simp [GetElem.getElem, Fin.natAdd] at h ⊢
      exact h
    rw [hY', hy']

@[path]
private lemma ndarray_mv
  [Mul α] [AddCommMonoid α]
-- given
  (A : NDArray α [d, n])
  (B : NDArray α [d, m])
  (x : NDArray α [n])
  (y : NDArray α [m]) :
-- imply
  (A.hstack B) ⬝ᵥ (NDArray.vstack x y) = id (α := NDArray α [d]) (A ⬝ᵥ x) + id (α := NDArray α [d]) (B ⬝ᵥ y) := by
-- proof
  change id (α := NDArray α [d]) ((A.hstack B) ⬝ᵥ (NDArray.vstack x y)) = id (α := NDArray α [d]) (A ⬝ᵥ x) + id (α := NDArray α [d]) (B ⬝ᵥ y)
  simp only [id]
  have hAB := Dot.eq.Stack_Sum_MulGetS.ndarray_mv (A.hstack B) (NDArray.vstack x y)
  have hA := Dot.eq.Stack_Sum_MulGetS.ndarray_mv A x
  have hB := Dot.eq.Stack_Sum_MulGetS.ndarray_mv B y
  rw [hAB, hA, hB]
  apply Eq.of.All_EqGetS.ndarray
  intro i
  have hrow := EqGetStack.ndarray (fun i : Fin d => ∑ p : Fin (n + m), id (α := NDArray α []) (A.hstack B)[i][p] * id (α := NDArray α []) (NDArray.vstack x y)[p]) i
  erw [hrow]
  have hadd := GetAdd.eq.AddGetS.ndarray
    ([i : d] ∑ p : Fin n, id (α := NDArray α []) A[i][p] * id (α := NDArray α []) x[p])
    ([i : d] ∑ p : Fin m, id (α := NDArray α []) B[i][p] * id (α := NDArray α []) y[p]) i
  rw [hadd]
  have hsumA := EqGetStack.ndarray (fun i : Fin d => ∑ p : Fin n, id (α := NDArray α []) A[i][p] * id (α := NDArray α []) x[p]) i
  have hsumB := EqGetStack.ndarray (fun i : Fin d => ∑ p : Fin m, id (α := NDArray α []) B[i][p] * id (α := NDArray α []) y[p]) i
  erw [hsumA, hsumB]
  let Ai : NDArray α [n] := A[i]
  let Bi : NDArray α [m] := B[i]
  let A' : NDArray α ([d] ++ n :: []) := A
  let B' : NDArray α ([d] ++ m :: []) := B
  have happ := GetAppend.eq.AppendGetS.ndarray A' B' i
  simp only [id] at happ
  have hsplit : (A.hstack B)[i] = NDArray.vstack Ai Bi := by
    exact happ.trans (by simp [Ai, Bi, A', B', GetElem.getElem])
  change ∑ p : Fin (n + m), id (α := NDArray α []) (A.hstack B)[i][p] * id (α := NDArray α []) (NDArray.vstack x y)[p] = Add.add (∑ p : Fin n, id (α := NDArray α []) Ai[p] * id (α := NDArray α []) x[p]) (∑ p : Fin m, id (α := NDArray α []) Bi[p] * id (α := NDArray α []) y[p])
  rw [hsplit]
  let f (p : Fin (n + m)) : NDArray α [] := id (α := NDArray α []) (NDArray.vstack Ai Bi)[p] * id (α := NDArray α []) (NDArray.vstack x y)[p]
  have hsum := Fintype.sum_equiv finSumFinEquiv (fun s : Fin n ⊕ Fin m => f (finSumFinEquiv s)) f (fun _ => rfl)
  have hsum_split : ∑ p : Fin (n + m), f p = Add.add (∑ p : Fin n, f (finSumFinEquiv (Sum.inl p))) (∑ p : Fin m, f (finSumFinEquiv (Sum.inr p))) := by
    rw [← hsum, Fintype.sum_sum_type]
    rfl
  refine Eq.trans hsum_split ?_
  refine congrArg₂ Add.add ?_ ?_
  ·
    apply Finset.sum_congr rfl
    intro p _
    simp only [f, id, finSumFinEquiv_apply_left]
    have hX' : (NDArray.vstack Ai Bi)[Fin.castAdd m p] = Ai[p] := by
      have h := GetAppend.eq.Get.ndarray Ai Bi p
      simp [GetElem.getElem, Fin.castAdd] at h ⊢
      rw [h]
    have hx' : (NDArray.vstack x y)[Fin.castAdd m p] = x[p] := by
      have h := GetAppend.eq.Get.ndarray x y p
      simp [GetElem.getElem, Fin.castAdd] at h ⊢
      rw [h]
    rw [hX', hx']
  ·
    apply Finset.sum_congr rfl
    intro p _
    simp only [f, id, finSumFinEquiv_apply_right]
    have hY' : (NDArray.vstack Ai Bi)[Fin.natAdd n p] = Bi[p] := by
      have h := GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray
        (i := n + (p : ℕ))
        (h₀ := Nat.le_add_right n p)
        (h₁ := Nat.add_lt_add_left p.isLt n) Ai Bi
      simp [GetElem.getElem, Fin.natAdd] at h ⊢
      exact h
    have hy' : (NDArray.vstack x y)[Fin.natAdd n p] = y[p] := by
      have h := GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray
        (i := n + (p : ℕ))
        (h₀ := Nat.le_add_right n p)
        (h₁ := Nat.add_lt_add_left p.isLt n) x y
      simp [GetElem.getElem, Fin.natAdd] at h ⊢
      exact h
    rw [hY', hy']

private lemma main_cell
  [Mul α] [AddCommMonoid α]
-- given
  (A : Tensor α [d, n])
  (B : Tensor α [d, m])
  (X : Tensor α [n, r])
  (Y : Tensor α [m, r])
  (i : Fin d)
  (j : Fin r) :
-- imply
  ∑ p : Fin (n + m), id (α := Tensor α []) (A.hstack B)[i][p] * id (α := Tensor α []) (Tensor.vstack X Y)[p][j] =
    Add.add
      (∑ p : Fin n, id (α := Tensor α []) A[i][p] * id (α := Tensor α []) X[p][j])
      (∑ p : Fin m, id (α := Tensor α []) B[i][p] * id (α := Tensor α []) Y[p][j]) := by
-- proof
  let f (p : Fin (n + m)) : Tensor α [] :=
    id (α := Tensor α []) (A.hstack B)[i][p] * id (α := Tensor α []) (Tensor.vstack X Y)[p][j]
  have hsum := Fintype.sum_equiv finSumFinEquiv (fun s : Fin n ⊕ Fin m => f (finSumFinEquiv s)) f (fun _ => rfl)
  have hsum_split : ∑ p : Fin (n + m), f p = Add.add (∑ p : Fin n, f (finSumFinEquiv (Sum.inl p))) (∑ p : Fin m, f (finSumFinEquiv (Sum.inr p))) := by
    rw [← hsum, Fintype.sum_sum_type]
    rfl
  refine Eq.trans hsum_split ?_
  refine congrArg₂ Add.add ?_ ?_
  ·
    apply Finset.sum_congr rfl
    intro p _
    simp only [f, id, finSumFinEquiv_apply_left]
    apply congrArg₂ HMul.hMul
    ·
      simpa [GetElem.getElem, Fin.castAdd] using GetHstack.eq.Get.of.Lt p.isLt A B i
    ·
      have hX' := GetAppend.eq.Get.fin X Y p
      have hX'' : (Tensor.vstack X Y).get ⟨(p : ℕ), Nat.lt_add_right m p.isLt⟩ = X.get ⟨(p : ℕ), p.isLt⟩ := hX'.trans (congrArg X.get (Eq.symm (Fin.eta p p.isLt)))
      simpa [GetElem.getElem, Fin.castAdd] using congrArg (fun t : Tensor α [r] => t.get ⟨(j : ℕ), j.isLt⟩) hX''
  ·
    apply Finset.sum_congr rfl
    intro p _
    simp only [f, id, finSumFinEquiv_apply_right]
    have hB' := GetHstack.eq.Get_Sub.of.GtAdd.Ge
      (j := n + (p : ℕ))
      (h₀ := Nat.le_add_right n p)
      (h₁ := Nat.add_lt_add_left p.isLt n) A B i
    apply congrArg₂ HMul.hMul
    ·
      simpa [GetElem.getElem, Fin.natAdd] using hB'
    ·
      have hY' := GetAppend.eq.Get_Sub.of.GtAdd.Ge
        (i := n + (p : ℕ))
        (h₀ := Nat.le_add_right n p)
        (h₁ := Nat.add_lt_add_left p.isLt n) X Y
      simp at hY'
      simpa [GetElem.getElem, Fin.natAdd] using congrArg (fun t : Tensor α [r] => t.get ⟨(j : ℕ), j.isLt⟩) hY'

private lemma ndarray_main_cell
  [Mul α] [AddCommMonoid α]
-- given
  (A : NDArray α [d, n])
  (B : NDArray α [d, m])
  (X : NDArray α [n, r])
  (Y : NDArray α [m, r])
  (i : Fin d)
  (j : Fin r) :
-- imply
  ∑ p : Fin (n + m), id (α := NDArray α []) (A.hstack B)[i][p] * id (α := NDArray α []) (NDArray.vstack X Y)[p][j] =
    Add.add
      (∑ p : Fin n, id (α := NDArray α []) A[i][p] * id (α := NDArray α []) X[p][j])
      (∑ p : Fin m, id (α := NDArray α []) B[i][p] * id (α := NDArray α []) Y[p][j]) := by
-- proof
  let f (p : Fin (n + m)) : NDArray α [] :=
    id (α := NDArray α []) (A.hstack B)[i][p] * id (α := NDArray α []) (NDArray.vstack X Y)[p][j]
  have hsum := Fintype.sum_equiv finSumFinEquiv (fun s : Fin n ⊕ Fin m => f (finSumFinEquiv s)) f (fun _ => rfl)
  have hsum_split : ∑ p : Fin (n + m), f p = Add.add (∑ p : Fin n, f (finSumFinEquiv (Sum.inl p))) (∑ p : Fin m, f (finSumFinEquiv (Sum.inr p))) := by
    rw [← hsum, Fintype.sum_sum_type]
    rfl
  refine Eq.trans hsum_split ?_
  refine congrArg₂ Add.add ?_ ?_
  ·
    apply Finset.sum_congr rfl
    intro p _
    simp only [f, id, finSumFinEquiv_apply_left]
    apply congrArg₂ HMul.hMul
    ·
      simpa [GetElem.getElem, Fin.castAdd] using GetHstack.eq.Get.of.Lt.ndarray p.isLt A B i
    ·
      have hX' := GetAppend.eq.Get.ndarray X Y p
      have hX'' : (NDArray.vstack X Y).get ⟨(p : ℕ), Nat.lt_add_right m p.isLt⟩ = X.get ⟨(p : ℕ), p.isLt⟩ := hX'.trans (congrArg X.get (Eq.symm (Fin.eta p p.isLt)))
      simpa [GetElem.getElem, Fin.castAdd] using congrArg (fun t : NDArray α [r] => t.get ⟨(j : ℕ), j.isLt⟩) hX''
  ·
    apply Finset.sum_congr rfl
    intro p _
    simp only [f, id, finSumFinEquiv_apply_right]
    have hB' := GetHstack.eq.Get_Sub.of.GtAdd.Ge.ndarray
      (j := n + (p : ℕ))
      (h₀ := Nat.le_add_right n p)
      (h₁ := Nat.add_lt_add_left p.isLt n) A B i
    apply congrArg₂ HMul.hMul
    ·
      simpa [GetElem.getElem, Fin.natAdd] using hB'
    ·
      have hY' := GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray
        (i := n + (p : ℕ))
        (h₀ := Nat.le_add_right n p)
        (h₁ := Nat.add_lt_add_left p.isLt n) X Y
      simp at hY'
      simpa [GetElem.getElem, Fin.natAdd] using congrArg (fun t : NDArray α [r] => t.get ⟨(j : ℕ), j.isLt⟩) hY'

private lemma main_row
  [Mul α] [AddCommMonoid α]
-- given
  (A : Tensor α [d, n])
  (B : Tensor α [d, m])
  (X : Tensor α [n, r])
  (Y : Tensor α [m, r])
  (i : Fin d) :
-- imply
  ([j < r] ∑ p : Fin (n + m), id (α := Tensor α []) (A.hstack B)[i][p] * id (α := Tensor α []) (Tensor.vstack X Y)[p][j]) =
    Add.add
      ([j < r] ∑ p : Fin n, id (α := Tensor α []) A[i][p] * id (α := Tensor α []) X[p][j])
      ([j < r] ∑ p : Fin m, id (α := Tensor α []) B[i][p] * id (α := Tensor α []) Y[p][j]) := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro j
  have hLj := EqGetStack.fin (fun j : Fin r => ∑ p : Fin (n + m), id (α := Tensor α []) (A.hstack B)[i][p] * id (α := Tensor α []) (Tensor.vstack X Y)[p][j]) j
  rw [hLj]
  have hAj := EqGetStack.fin
    (fun j : Fin r => ∑ p : Fin n, id (α := Tensor α []) A[i][p] * id (α := Tensor α []) X[p][j]) j
  have hBj := EqGetStack.fin
    (fun j : Fin r => ∑ p : Fin m, id (α := Tensor α []) B[i][p] * id (α := Tensor α []) Y[p][j]) j
  have haddj := GetAdd.eq.AddGetS.fin
    ([j < r] ∑ p : Fin n, id (α := Tensor α []) A[i][p] * id (α := Tensor α []) X[p][j])
    ([j < r] ∑ p : Fin m, id (α := Tensor α []) B[i][p] * id (α := Tensor α []) Y[p][j]) j
  erw [haddj]
  erw [hAj, hBj]
  apply main_cell A B X Y i j

private lemma ndarray_main_row
  [Mul α] [AddCommMonoid α]
-- given
  (A : NDArray α [d, n])
  (B : NDArray α [d, m])
  (X : NDArray α [n, r])
  (Y : NDArray α [m, r])
  (i : Fin d) :
-- imply
  ([j : r] ∑ p : Fin (n + m), id (α := NDArray α []) (A.hstack B)[i][p] * id (α := NDArray α []) (NDArray.vstack X Y)[p][j]) =
    Add.add
      ([j : r] ∑ p : Fin n, id (α := NDArray α []) A[i][p] * id (α := NDArray α []) X[p][j])
      ([j : r] ∑ p : Fin m, id (α := NDArray α []) B[i][p] * id (α := NDArray α []) Y[p][j]) := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro j
  have hLj := EqGetStack.ndarray (fun j : Fin r => ∑ p : Fin (n + m), id (α := NDArray α []) (A.hstack B)[i][p] * id (α := NDArray α []) (NDArray.vstack X Y)[p][j]) j
  erw [hLj]
  have hAj := EqGetStack.ndarray
    (fun j : Fin r => ∑ p : Fin n, id (α := NDArray α []) A[i][p] * id (α := NDArray α []) X[p][j]) j
  have hBj := EqGetStack.ndarray
    (fun j : Fin r => ∑ p : Fin m, id (α := NDArray α []) B[i][p] * id (α := NDArray α []) Y[p][j]) j
  have haddj := GetAdd.eq.AddGetS.ndarray
    ([j : r] ∑ p : Fin n, id (α := NDArray α []) A[i][p] * id (α := NDArray α []) X[p][j])
    ([j : r] ∑ p : Fin m, id (α := NDArray α []) B[i][p] * id (α := NDArray α []) Y[p][j]) j
  erw [haddj]
  erw [hAj, hBj]
  apply ndarray_main_cell A B X Y i j

/--
Matrix–matrix product of a column-block hstack with a row-block append.
-/
@[path]
private lemma main
  [Mul α] [AddCommMonoid α]
-- given
  (A : Tensor α [d, n])
  (B : Tensor α [d, m])
  (X : Tensor α [n, r])
  (Y : Tensor α [m, r]) :
-- imply
  (A.hstack B) ⬝ᵥ (Tensor.vstack X Y) = id (α := Tensor α [d, r]) (A ⬝ᵥ X) + id (α := Tensor α [d, r]) (B ⬝ᵥ Y) := by
-- proof
  change id (α := Tensor α [d, r]) ((A.hstack B) ⬝ᵥ (Tensor.vstack X Y)) = id (α := Tensor α [d, r]) (A ⬝ᵥ X) + id (α := Tensor α [d, r]) (B ⬝ᵥ Y)
  simp only [id]
  have hAB := Dot.eq.Stack_Sum_MulGetS (A.hstack B) (Tensor.vstack X Y)
  have hA := Dot.eq.Stack_Sum_MulGetS A X
  have hB := Dot.eq.Stack_Sum_MulGetS B Y
  rw [hAB, hA, hB]
  apply Eq.of.All_EqGetS.fin
  intro i
  have hrow := EqGetStack.fin (fun i : Fin d => [j < r] ∑ p : Fin (n + m), id (α := Tensor α []) (A.hstack B)[i][p] * id (α := Tensor α []) (Tensor.vstack X Y)[p][j]) i
  rw [hrow]
  have hadd := GetAdd.eq.AddGetS.fin
    ([i < d] [j < r] ∑ p : Fin n, id (α := Tensor α []) A[i][p] * id (α := Tensor α []) X[p][j])
    ([i < d] [j < r] ∑ p : Fin m, id (α := Tensor α []) B[i][p] * id (α := Tensor α []) Y[p][j]) i
  rw [hadd]
  have hsumA := EqGetStack.fin (fun i : Fin d => [j < r] ∑ p : Fin n, id (α := Tensor α []) A[i][p] * id (α := Tensor α []) X[p][j]) i
  have hsumB := EqGetStack.fin (fun i : Fin d => [j < r] ∑ p : Fin m, id (α := Tensor α []) B[i][p] * id (α := Tensor α []) Y[p][j]) i
  rw [hsumA, hsumB]
  apply main_row A B X Y i

@[path]
private lemma ndarray
  [Mul α] [AddCommMonoid α]
-- given
  (A : NDArray α [d, n])
  (B : NDArray α [d, m])
  (X : NDArray α [n, r])
  (Y : NDArray α [m, r]) :
-- imply
  (A.hstack B) ⬝ᵥ (NDArray.vstack X Y) = id (α := NDArray α [d, r]) (A ⬝ᵥ X) + id (α := NDArray α [d, r]) (B ⬝ᵥ Y) := by
-- proof
  change id (α := NDArray α [d, r]) ((A.hstack B) ⬝ᵥ (NDArray.vstack X Y)) = id (α := NDArray α [d, r]) (A ⬝ᵥ X) + id (α := NDArray α [d, r]) (B ⬝ᵥ Y)
  simp only [id]
  have hAB := Dot.eq.Stack_Sum_MulGetS.ndarray (A.hstack B) (NDArray.vstack X Y)
  have hA := Dot.eq.Stack_Sum_MulGetS.ndarray A X
  have hB := Dot.eq.Stack_Sum_MulGetS.ndarray B Y
  rw [hAB, hA, hB]
  apply Eq.of.All_EqGetS.ndarray
  intro i
  have hrow := EqGetStack.ndarray (fun i : Fin d => [j : r] ∑ p : Fin (n + m), id (α := NDArray α []) (A.hstack B)[i][p] * id (α := NDArray α []) (NDArray.vstack X Y)[p][j]) i
  erw [hrow]
  have hadd := GetAdd.eq.AddGetS.ndarray
    ([i : d] [j : r] ∑ p : Fin n, id (α := NDArray α []) A[i][p] * id (α := NDArray α []) X[p][j])
    ([i : d] [j : r] ∑ p : Fin m, id (α := NDArray α []) B[i][p] * id (α := NDArray α []) Y[p][j]) i
  rw [hadd]
  have hsumA := EqGetStack.ndarray (fun i : Fin d => [j : r] ∑ p : Fin n, id (α := NDArray α []) A[i][p] * id (α := NDArray α []) X[p][j]) i
  have hsumB := EqGetStack.ndarray (fun i : Fin d => [j : r] ∑ p : Fin m, id (α := NDArray α []) B[i][p] * id (α := NDArray α []) Y[p][j]) i
  erw [hsumA, hsumB]
  apply ndarray_main_row A B X Y i


-- created on 2026-08-23
-- updated on 2026-12-29
