import Lemma.Tensor.Dot.eq.Stack_Sum_MulGetS
import Lemma.Tensor.Stack.eq.AppendStackS
import Def.FunctionFin_Tensor.Tensor_Cons
open Tensor
set_option maxHeartbeats 200000


@[path]
private lemma stack
  [Mul α] [AddCommMonoid α]
-- given
  (A : Tensor α [n, k])
  (B : Tensor α [m, k])
  (C : Tensor α [k, l]) :
-- imply
  [i < n + m] [j < l] ∑ p : Fin k, id (α := Tensor α []) (Tensor.vstack A B)[i][p] * id (α := Tensor α []) C[p][j] = Tensor.vstack ([i < n] [j < l] ∑ p : Fin k, id (α := Tensor α []) A[i][p] * id (α := Tensor α []) C[p][j]) ([i < m] [j < l] ∑ p : Fin k, id (α := Tensor α []) B[i][p] * id (α := Tensor α []) C[p][j]) := by
-- proof
  have get_stack {a : ℕ} {s : List ℕ} (f : Fin a → Tensor α s) (i : Fin a) :
    (Stack a f).get i = f i := EqGetStack.fin f i
  let g (i : ℕ) : Tensor α [l] :=
    [j < l] ∑ p : Fin k,
      id (α := Tensor α [])
        (if h : i < n then
          (A.get ⟨i, by simp [Tensor.length]; exact h⟩)[p]
        else if h' : i - n < m then
          (B.get ⟨i - n, by simp [Tensor.length]; exact h'⟩)[p]
        else
          0) *
        id (α := Tensor α []) C[p][j]
  have hAB :
    [i < n + m] [j < l] ∑ p : Fin k, id (α := Tensor α []) (Tensor.vstack A B)[i][p] * id (α := Tensor α []) C[p][j] =
      [i < n + m] g i := by
    apply Eq.of.All_EqGetS.fin
    intro i
    apply Eq.of.All_EqGetS.fin
    intro j
    simp [GetElem.getElem, Tensor.length]
    rw [get_stack, get_stack, get_stack, get_stack]
    simp
    congr 1
    funext p
    if hi : (i : ℕ) < n then
      simp [hi]
      have hrow := GetAppend.eq.Get.of.Lt (A := A) (B := B) hi
      simp [GetElem.getElem, Tensor.length] at hrow ⊢
      rw [hrow]
      rfl
    else
      have hge : n ≤ (i : ℕ) := Nat.le_of_not_lt hi
      have hi' : (i : ℕ) - n < m := Nat.sub_lt_left_of_lt_add hge i.isLt
      simp [hi, hi']
      have hrow := GetAppend.eq.Get_Sub.of.GtAdd.Ge (A := A) (B := B) hge i.isLt
      simp [GetElem.getElem, Tensor.length] at hrow ⊢
      rw [hrow]
      rfl
  have hsplit : [i < n + m] g i = Tensor.vstack ([i < n] g i) ([i < m] g (n + i)) :=
    Stack.eq.AppendStackS (n := n) (j := m) g
  have hA : [i < n] g i =
      [i < n] [j < l] ∑ p : Fin k, id (α := Tensor α []) A[i][p] * id (α := Tensor α []) C[p][j] := by
    apply Eq.of.All_EqGetS.fin
    intro i
    apply Eq.of.All_EqGetS.fin
    intro j
    simp [GetElem.getElem, Tensor.length]
    rw [get_stack, get_stack, get_stack, get_stack]
    simp [GetElem.getElem, i.isLt]
    rfl
  have hB : [i < m] g (n + i) =
      [i < m] [j < l] ∑ p : Fin k, id (α := Tensor α []) B[i][p] * id (α := Tensor α []) C[p][j] := by
    apply Eq.of.All_EqGetS.fin
    intro i
    apply Eq.of.All_EqGetS.fin
    intro j
    simp [GetElem.getElem, Tensor.length]
    rw [get_stack, get_stack, get_stack, get_stack]
    have hlt : ¬ n + (i : ℕ) < n := Nat.not_lt_of_ge (Nat.le_add_right n i)
    have hidx : n + (i : ℕ) - n = (i : ℕ) := Nat.add_sub_cancel_left n i
    have hlenB : B.length = m := EqLength B
    simp [GetElem.getElem, hlt]
    have hget :
      B.get ⟨n + (i : ℕ) - n, by simp [hlenB, hidx]⟩ =
        B.get ⟨(i : ℕ), by simp [hlenB]⟩ := by
      congr
    rw [hget]
    convert rfl
    congr
    rfl
  rw [hAB, hsplit, hA, hB]

@[path]
private lemma ndarray_stack
  [Mul α] [AddCommMonoid α]
-- given
  (A : NDArray α [n, k])
  (B : NDArray α [m, k])
  (C : NDArray α [k, l]) :
-- imply
  [i : n + m] [j : l] ∑ p : Fin k, id (α := NDArray α []) (NDArray.vstack A B)[i][p] * id (α := NDArray α []) C[p][j] = NDArray.vstack ([i : n] [j : l] ∑ p : Fin k, id (α := NDArray α []) A[i][p] * id (α := NDArray α []) C[p][j]) ([i : m] [j : l] ∑ p : Fin k, id (α := NDArray α []) B[i][p] * id (α := NDArray α []) C[p][j]) := by
-- proof
  have get_stack {a : ℕ} {s : List ℕ} (f : Fin a → NDArray α s) (i : Fin a) :
    (NDArray.Stack a f).get i = f i :=
    (rfl : (NDArray.Stack a f).get i = (NDArray.Stack a f)[i]).trans
      ((EqGetStack.ndarray f i).trans rfl)
  let g (i : ℕ) : NDArray α [l] :=
    [j : l] ∑ p : Fin k,
      id (α := NDArray α [])
        (if h : i < n then
          (A.get ⟨i, by simp [NDArray.length]; exact h⟩)[p]
        else if h' : i - n < m then
          (B.get ⟨i - n, by simp [NDArray.length]; exact h'⟩)[p]
        else
          0) *
        id (α := NDArray α []) C[p][j]
  have hAB :
    [i : n + m] [j : l] ∑ p : Fin k, id (α := NDArray α []) (NDArray.vstack A B)[i][p] * id (α := NDArray α []) C[p][j] =
      [i : n + m] g i := by
    apply Eq.of.All_EqGetS.ndarray
    intro i
    apply Eq.of.All_EqGetS.ndarray
    intro j
    simp [GetElem.getElem, NDArray.length]
    rw [get_stack, get_stack, get_stack, get_stack]
    simp
    congr 1
    funext p
    if hi : (i : ℕ) < n then
      simp [hi]
      have hrow := GetAppend.eq.Get.of.Lt.ndarray (A := A) (B := B) hi
      simp [GetElem.getElem, NDArray.length] at hrow ⊢
      rw [hrow]
      rfl
    else
      have hge : n ≤ (i : ℕ) := Nat.le_of_not_lt hi
      have hi' : (i : ℕ) - n < m := Nat.sub_lt_left_of_lt_add hge i.isLt
      simp [hi, hi']
      have hrow := GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray (A := A) (B := B) hge i.isLt
      simp [GetElem.getElem, NDArray.length] at hrow ⊢
      rw [hrow]
      rfl
  have hsplit : [i : n + m] g i = NDArray.vstack ([i : n] g i) ([i : m] g (n + i)) :=
    Stack.eq.AppendStackS.ndarray (n := n) (j := m) g
  have hA : [i : n] g i =
      [i : n] [j : l] ∑ p : Fin k, id (α := NDArray α []) A[i][p] * id (α := NDArray α []) C[p][j] := by
    apply Eq.of.All_EqGetS.ndarray
    intro i
    apply Eq.of.All_EqGetS.ndarray
    intro j
    simp [GetElem.getElem, NDArray.length]
    rw [get_stack, get_stack, get_stack, get_stack]
    simp [GetElem.getElem, i.isLt]
    rfl
  have hB : [i : m] g (n + i) =
      [i : m] [j : l] ∑ p : Fin k, id (α := NDArray α []) B[i][p] * id (α := NDArray α []) C[p][j] := by
    apply Eq.of.All_EqGetS.ndarray
    intro i
    apply Eq.of.All_EqGetS.ndarray
    intro j
    simp [GetElem.getElem, NDArray.length]
    rw [get_stack, get_stack, get_stack, get_stack]
    have hlt : ¬ n + (i : ℕ) < n := Nat.not_lt_of_ge (Nat.le_add_right n i)
    have hidx : n + (i : ℕ) - n = (i : ℕ) := Nat.add_sub_cancel_left n i
    have hlenB : B.length = m := EqLength.ndarray B
    simp [GetElem.getElem, hlt]
    have hget :
      B.get ⟨n + (i : ℕ) - n, by simp [hlenB, hidx]⟩ =
        B.get ⟨(i : ℕ), by simp [hlenB]⟩ := by
      congr
    rw [hget]
    convert rfl
    congr
    rfl
  rw [hAB, hsplit, hA, hB]

@[path]
private lemma main
  [Mul α] [AddCommMonoid α]
-- given
  (A : Tensor α [n, k])
  (B : Tensor α [m, k])
  (C : Tensor α [k, l]) :
-- imply
  Tensor.vstack A B ⬝ᵥ C = Tensor.vstack (id (α := Tensor α [n, l]) (A ⬝ᵥ C)) (id (α := Tensor α [m, l]) (B ⬝ᵥ C)) := by
-- proof
  rw [Dot.eq.Stack_Sum_MulGetS (Tensor.vstack A B) C]
  rw [Dot.eq.Stack_Sum_MulGetS A C]
  rw [Dot.eq.Stack_Sum_MulGetS B C]
  dsimp [HAppend.hAppend]
  have hstack := stack A B C
  simp [List.matmul_shape, List.broadcast_shape] at hstack ⊢
  exact hstack

@[path]
private lemma ndarray
  [Mul α] [AddCommMonoid α]
-- given
  (A : NDArray α [n, k])
  (B : NDArray α [m, k])
  (C : NDArray α [k, l]) :
-- imply
  NDArray.vstack A B ⬝ᵥ C = NDArray.vstack (id (α := NDArray α [n, l]) (A ⬝ᵥ C)) (id (α := NDArray α [m, l]) (B ⬝ᵥ C)) := by
-- proof
  rw [Dot.eq.Stack_Sum_MulGetS.ndarray (NDArray.vstack A B) C]
  rw [Dot.eq.Stack_Sum_MulGetS.ndarray A C]
  rw [Dot.eq.Stack_Sum_MulGetS.ndarray B C]
  dsimp [HAppend.hAppend]
  have hstack := ndarray_stack A B C
  simp [List.matmul_shape, List.broadcast_shape] at hstack ⊢
  exact hstack

@[path]
private lemma stack_mv
  [Mul α] [AddCommMonoid α]
-- given
  (A : Tensor α [n, k])
  (B : Tensor α [m, k])
  (C : Tensor α [k]) :
-- imply
  [i < n + m] ∑ p : Fin k, id (α := Tensor α []) (Tensor.vstack A B)[i][p] * id (α := Tensor α []) C[p] =
    Tensor.vstack ([i < n] ∑ p : Fin k, id (α := Tensor α []) A[i][p] * id (α := Tensor α []) C[p])
      ([i < m] ∑ p : Fin k, id (α := Tensor α []) B[i][p] * id (α := Tensor α []) C[p]) := by
-- proof
  let g (i : ℕ) : Tensor α [] :=
    ∑ p : Fin k, id (α := Tensor α [])
      (if h : i < n then
        (A.get ⟨i, by simp [Tensor.length]; exact h⟩)[p]
      else if h' : i - n < m then
        (B.get ⟨i - n, by simp [Tensor.length]; exact h'⟩)[p]
      else
        0) * id (α := Tensor α []) C[p]
  have hAB : [i < n + m] ∑ p : Fin k, id (α := Tensor α []) (Tensor.vstack A B)[i][p] * id (α := Tensor α []) C[p] = [i < n + m] g i := by
    apply Eq.of.All_EqGetS.fin
    intro i
    have hL := EqGetStack.fin
      (fun i : Fin (n + m) => ∑ p : Fin k, id (α := Tensor α []) (Tensor.vstack A B)[i][p] * id (α := Tensor α []) C[p]) i
    have hG := EqGetStack.fin (fun i : Fin (n + m) => g i) i
    rw [hL, hG]
    simp [g]
    congr 1
    funext p
    if hi : (i : ℕ) < n then
      simp [hi]
      have hrow := GetAppend.eq.Get.of.Lt (A := A) (B := B) hi
      simp [GetElem.getElem] at hrow ⊢
      rw [hrow]
    else
      have hge : n ≤ (i : ℕ) := Nat.le_of_not_lt hi
      have hi' : (i : ℕ) - n < m := Nat.sub_lt_left_of_lt_add hge i.isLt
      simp [hi, hi']
      have hrow := GetAppend.eq.Get_Sub.of.GtAdd.Ge (A := A) (B := B) hge i.isLt
      simp [GetElem.getElem] at hrow ⊢
      rw [hrow]
  have hsplit : [i < n + m] g i = Tensor.vstack ([i < n] g i) ([i < m] g (n + i)) := Stack.eq.AppendStackS (n := n) (j := m) g
  have hA : [i < n] g i = [i < n] ∑ p : Fin k, id (α := Tensor α []) A[i][p] * id (α := Tensor α []) C[p] := by
    apply Eq.of.All_EqGetS.fin
    intro i
    have hL := EqGetStack.fin (fun i : Fin n => g i) i
    have hR := EqGetStack.fin
      (fun i : Fin n => ∑ p : Fin k, id (α := Tensor α []) A[i][p] * id (α := Tensor α []) C[p]) i
    rw [hL, hR]
    simp [g, GetElem.getElem, i.isLt]
    rfl
  have hB : [i < m] g (n + i) = [i < m] ∑ p : Fin k, id (α := Tensor α []) B[i][p] * id (α := Tensor α []) C[p] := by
    apply Eq.of.All_EqGetS.fin
    intro i
    have hL := EqGetStack.fin (fun i : Fin m => g (n + (i : ℕ))) i
    have hR := EqGetStack.fin (fun i : Fin m => ∑ p : Fin k, id (α := Tensor α []) B[i][p] * id (α := Tensor α []) C[p]) i
    rw [hL, hR]
    have hlt : ¬ n + (i : ℕ) < n := Nat.not_lt_of_ge (Nat.le_add_right n i)
    have hidx : n + (i : ℕ) - n = (i : ℕ) := Nat.add_sub_cancel_left n i
    have hlenB : B.length = m := EqLength B
    simp [g, GetElem.getElem, hlt]
    have hget : B.get ⟨n + (i : ℕ) - n, by simp [hlenB, hidx]⟩ = B.get ⟨(i : ℕ), by simp [hlenB]⟩ := by
      congr
    rw [hget]
    convert rfl
    congr
  rw [hAB, hsplit, hA, hB]

@[path]
private lemma ndarray_stack_mv
  [Mul α] [AddCommMonoid α]
-- given
  (A : NDArray α [n, k])
  (B : NDArray α [m, k])
  (C : NDArray α [k]) :
-- imply
  [i : n + m] ∑ p : Fin k, id (α := NDArray α []) (NDArray.vstack A B)[i][p] * id (α := NDArray α []) C[p] =
    NDArray.vstack ([i : n] ∑ p : Fin k, id (α := NDArray α []) A[i][p] * id (α := NDArray α []) C[p])
      ([i : m] ∑ p : Fin k, id (α := NDArray α []) B[i][p] * id (α := NDArray α []) C[p]) := by
-- proof
  let g (i : ℕ) : NDArray α [] :=
    ∑ p : Fin k, id (α := NDArray α [])
      (if h : i < n then
        (A.get ⟨i, by simp [NDArray.length]; exact h⟩)[p]
      else if h' : i - n < m then
        (B.get ⟨i - n, by simp [NDArray.length]; exact h'⟩)[p]
      else
        0) * id (α := NDArray α []) C[p]
  have hAB : [i : n + m] ∑ p : Fin k, id (α := NDArray α []) (NDArray.vstack A B)[i][p] * id (α := NDArray α []) C[p] = [i : n + m] g i := by
    apply Eq.of.All_EqGetS.ndarray
    intro i
    have hL := EqGetStack.ndarray
      (fun i : Fin (n + m) => ∑ p : Fin k, id (α := NDArray α []) (NDArray.vstack A B)[i][p] * id (α := NDArray α []) C[p]) i
    have hG := EqGetStack.ndarray (fun i : Fin (n + m) => g i) i
    erw [hL, hG]
    simp [g]
    congr 1
    funext p
    if hi : (i : ℕ) < n then
      simp [hi]
      have hrow := GetAppend.eq.Get.of.Lt.ndarray (A := A) (B := B) hi
      simp [GetElem.getElem] at hrow ⊢
      rw [hrow]
    else
      have hge : n ≤ (i : ℕ) := Nat.le_of_not_lt hi
      have hi' : (i : ℕ) - n < m := Nat.sub_lt_left_of_lt_add hge i.isLt
      simp [hi, hi']
      have hrow := GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray (A := A) (B := B) hge i.isLt
      simp [GetElem.getElem] at hrow ⊢
      rw [hrow]
  have hsplit : [i : n + m] g i = NDArray.vstack ([i : n] g i) ([i : m] g (n + i)) := Stack.eq.AppendStackS.ndarray (n := n) (j := m) g
  have hA : [i : n] g i = [i : n] ∑ p : Fin k, id (α := NDArray α []) A[i][p] * id (α := NDArray α []) C[p] := by
    apply Eq.of.All_EqGetS.ndarray
    intro i
    have hL := EqGetStack.ndarray (fun i : Fin n => g i) i
    have hR := EqGetStack.ndarray
      (fun i : Fin n => ∑ p : Fin k, id (α := NDArray α []) A[i][p] * id (α := NDArray α []) C[p]) i
    erw [hL, hR]
    simp [g, GetElem.getElem, i.isLt]
    rfl
  have hB : [i : m] g (n + i) = [i : m] ∑ p : Fin k, id (α := NDArray α []) B[i][p] * id (α := NDArray α []) C[p] := by
    apply Eq.of.All_EqGetS.ndarray
    intro i
    have hL := EqGetStack.ndarray (fun i : Fin m => g (n + (i : ℕ))) i
    have hR := EqGetStack.ndarray (fun i : Fin m => ∑ p : Fin k, id (α := NDArray α []) B[i][p] * id (α := NDArray α []) C[p]) i
    erw [hL, hR]
    have hlt : ¬ n + (i : ℕ) < n := Nat.not_lt_of_ge (Nat.le_add_right n i)
    have hidx : n + (i : ℕ) - n = (i : ℕ) := Nat.add_sub_cancel_left n i
    have hlenB : B.length = m := EqLength.ndarray B
    simp [g, GetElem.getElem, hlt]
    have hget : B.get ⟨n + (i : ℕ) - n, by simp [hlenB, hidx]⟩ = B.get ⟨(i : ℕ), by simp [hlenB]⟩ := by
      congr
    rw [hget]
    convert rfl
    congr
  rw [hAB, hsplit, hA, hB]

/--
Matrix–vector product distributes over row-block append.
-/
@[path]
private lemma mv
  [Mul α] [AddCommMonoid α]
-- given
  (A : Tensor α [n, k])
  (B : Tensor α [m, k])
  (C : Tensor α [k]) :
-- imply
  Tensor.vstack A B ⬝ᵥ C = Tensor.vstack (id (α := Tensor α [n]) (A ⬝ᵥ C)) (id (α := Tensor α [m]) (B ⬝ᵥ C)) := by
-- proof
  have hAB := Dot.eq.Stack_Sum_MulGetS.mv (Tensor.vstack A B) C
  have hA := Dot.eq.Stack_Sum_MulGetS.mv A C
  have hB := Dot.eq.Stack_Sum_MulGetS.mv B C
  have hstack := stack_mv A B C
  have hcast : cast (by simp [List.matmul_shape]) (Dot.dot (Tensor.vstack A B) C) = Tensor.vstack (cast (by simp [List.matmul_shape]) (Dot.dot A C) : Tensor α [n]) (cast (by simp [List.matmul_shape]) (Dot.dot B C) : Tensor α [m]) := by
    rwa [hAB, hA, hB]
  have hinv : (Tensor.vstack A B) ⬝ᵥ C = cast (by simp [List.matmul_shape]) (cast (by simp [List.matmul_shape]) (Dot.dot (Tensor.vstack A B) C) : Tensor α [n + m]) := by
    simp
  change (Tensor.vstack A B) ⬝ᵥ C = cast (by simp [List.matmul_shape]) (Tensor.vstack (cast (by simp [List.matmul_shape]) (Dot.dot A C) : Tensor α [n]) (cast (by simp [List.matmul_shape]) (Dot.dot B C) : Tensor α [m]))
  rw [hinv, hcast]

@[path]
private lemma ndarray_mv
  [Mul α] [AddCommMonoid α]
-- given
  (A : NDArray α [n, k])
  (B : NDArray α [m, k])
  (C : NDArray α [k]) :
-- imply
  NDArray.vstack A B ⬝ᵥ C = NDArray.vstack (id (α := NDArray α [n]) (A ⬝ᵥ C)) (id (α := NDArray α [m]) (B ⬝ᵥ C)) := by
-- proof
  have hAB := Dot.eq.Stack_Sum_MulGetS.ndarray_mv (NDArray.vstack A B) C
  have hA := Dot.eq.Stack_Sum_MulGetS.ndarray_mv A C
  have hB := Dot.eq.Stack_Sum_MulGetS.ndarray_mv B C
  have hstack := ndarray_stack_mv A B C
  have hcast : cast (by simp [List.matmul_shape]) (Dot.dot (NDArray.vstack A B) C) = NDArray.vstack (cast (by simp [List.matmul_shape]) (Dot.dot A C) : NDArray α [n]) (cast (by simp [List.matmul_shape]) (Dot.dot B C) : NDArray α [m]) := by
    rwa [hAB, hA, hB]
  have hinv : (NDArray.vstack A B) ⬝ᵥ C = cast (by simp [List.matmul_shape]) (cast (by simp [List.matmul_shape]) (Dot.dot (NDArray.vstack A B) C) : NDArray α [n + m]) := by
    simp
  change (NDArray.vstack A B) ⬝ᵥ C = cast (by simp [List.matmul_shape]) (NDArray.vstack (cast (by simp [List.matmul_shape]) (Dot.dot A C) : NDArray α [n]) (cast (by simp [List.matmul_shape]) (Dot.dot B C) : NDArray α [m]))
  rw [hinv, hcast]


-- created on 2021-11-20
-- updated on 2026-12-29
