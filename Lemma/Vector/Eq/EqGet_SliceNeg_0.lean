import Initialize.Tactic.Attr.Basic
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
import Instance.CoeDep.FunctionFin.Type.FunctionFin
import Lemma.Nat.Delta.eq.Ite
import Lemma.Matrix.«Get1.eq.Stack_KroneckerDelta»
import Lemma.Vector.GetAppend.eq.Ite_Get
import Lemma.Vector.GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Data.List
import Def.Data.Vector.Basic
open Nat Vector Matrix
open scoped Matrix


def D {n k : ℕ} {α : Type*} [Zero α] [One α] [NatCast α] (i : Fin n) (x : Fin (n * k) → α) : Fin (n * k) → α :=
  fun j =>
    if hj : j < n then
      (Bool.toNat ((j : ℕ) = (i : ℕ)) : α)
    else
      x[j - n]'(by have := j.isLt; omega)


def U {n k : ℕ} {α : Type*} [Zero α] (x : Fin (n * k) → α) : Fin (n * k) → α :=
  fun j =>
    if h : (j : ℕ) + n < n * k then
      x[(j : ℕ) + n]'h
    else
      0

private lemma sign_neg_succ
-- given
  (n : ℕ) :
-- imply
  (-1 + -↑n : ℤ).sign = -1 := by
-- proof
  have : (-1 + -↑n : ℤ) < 0 := by omega
  exact Int.sign_eq_neg_one_of_neg this

private lemma len_slice
  {n k : ℕ}
-- given
  (h_k : k ≥ 1) :
-- imply
  n + (⟨(0 : ℤ), (-(n : ℤ)), (1 : ℤ)⟩ : Slice).length (n * k) = n * k := by
-- proof
  cases n with
  | zero => simp [Slice.length, Slice.Add_Mul_DivSub1Sign_2]
  | succ n =>
    simp [Slice.length, Slice.Add_Mul_DivSub1Sign_2, sign_neg_succ]
    have hnonneg : 0 ≤ (-1 + -↑n + (↑n + 1) * ↑k : ℤ) := by
      have : (↑n + 1) * (1 : ℤ) ≤ (↑n + 1) * ↑k :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast h_k) (by omega)
      omega
    rw [max_eq_left hnonneg]
    have hcast : (-1 + -↑n + (↑n + 1) * ↑k : ℤ) = ↑((n + 1) * k - (n + 1)) := by
      rw [Nat.cast_sub]
      ·
        push_cast
        ring
      · exact Nat.le_mul_of_pos_right _ h_k
    rw [hcast]
    simp
    have : (n + 1) * k - (n + 1) + (n + 1) = (n + 1) * k :=
      Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ h_k)
    omega

/--
Equation (2) of [Shiv and Quirk, "Novel positional encodings to enable tree-based transformers"](https://proceedings.neurips.cc/paper/2019/hash/6e0917469214d8fbd8c517dcdc6b8dcf-Abstract.html) (NeurIPS 2019): `Dᵢ x = eᵢⁿ ; x[:-n]`.
`n` is the degree of the tree, the number of children a node can have.
`k` is the maximum tree depth for which the positional constraint is preserved.
Each positional encoding is a vector of length `n * k`.
`D[i]` prepends the one-hot vector of `i` and drops the last `n` entries of `x`, so it acts as a FIFO queue of blocks of length `n`: the newest block enters at the front, and the oldest block leaves from the end.
-/
private lemma D_equal
  [AddMonoidWithOne α]
  [NeZero (k : ℕ)]
  {n : ℕ}
-- given
  (i : Fin n)
  (x : Fin (n * k) → α) :
-- imply
  have : Fact (n + (n * k - n) = n * k) := ⟨by have := Nat.le_mul_of_pos_right n (NeZero.pos k); omega⟩
  have : Fact ((⟨(0 : ℤ), (-(n : ℤ)), (1 : ℤ)⟩ : Slice).length (n * k) = n * k - n) := ⟨by have := len_slice (n := n) (k := k) NeZero.one_le; omega⟩
  D[i] x = (((1 : α ^ (n × n))[i] : Fin n → α) ++ (x[:-n] : Fin (n * k - n) → α) : Fin (n * k) → α) := by
-- proof
  rw [Matrix.«Get1.eq.Stack_KroneckerDelta» (α := α) i]
  funext j
  unfold D
  simp only [getElem]
  have cast_apply {n m : ℕ} (h : n = m) (f : Fin n → α) (j : Fin m) (hj : (j : ℕ) < n) :
    cast (congrArg (fun t => Fin t → α) h) f j = f ⟨j, hj⟩ := by
    subst h
    rfl
  have hsum : n + (n * k - n) = n * k := by
    have : n ≤ n * k := Nat.le_mul_of_pos_right n NeZero.one_le
    omega
  have hjn : (j : ℕ) < n + (n * k - n) := by
    have := j.isLt
    omega
  conv_rhs => erw [cast_apply hsum _ _ hjn]
  rw [GetAppend.eq.Ite_Get.fun]
  split_ifs with h
  · rfl
  ·
    rename_i h
    have hlen := (len_slice (n := n) (k := k) NeZero.one_le)
    have hj := j.isLt
    have hlt : (j : ℕ) - n < (⟨(0 : ℤ), (-(n : ℤ)), (1 : ℤ)⟩ : Slice).length (n * k) := by omega
    have hslice : (⟨(0 : ℤ), (-(n : ℤ)), (1 : ℤ)⟩ : Slice).length (n * k) = n * k - n := by omega
    have hlt' : (j : ℕ) - n < (⟨(0 : ℤ), (-(n : ℤ)), (1 : ℤ)⟩ : Slice).length (n * k) := hlt
    conv_rhs => erw [cast_apply hslice _ _ hlt']
    simp [Function.getSliceFin, Slice.indices]
    have hidx := GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0
      (a := (0 : ℤ)) (b := (-(n : ℤ))) (N := n * k) (d := 1) (by decide)
      ⟨(j : ℕ) - n, hlt⟩
    simp [Slice.Add_Mul_DivSub1Sign_2] at hidx
    apply congrArg x
    apply Fin.ext
    convert hidx.symm using 1

private lemma sign_nat
-- given
  (n : ℕ) :
-- imply
  (n : ℤ).sign = if n = 0 then 0 else 1 := by
-- proof
  cases n with
  | zero => simp
  | succ n =>
    rw [Int.sign_eq_one_of_pos (by omega)]
    simp

private lemma len_slice_from
  {n k : ℕ}
-- given
  (h_k : k ≥ 1) :
-- imply
  (⟨(n : ℤ), ((n * k : ℕ) : ℤ), (1 : ℤ)⟩ : Slice).length (n * k) = n * k - n := by
-- proof
  simp [Slice.length, Slice.Add_Mul_DivSub1Sign_2, sign_nat]
  have hn : n ≤ n * k := Nat.le_mul_of_pos_right n h_k
  split_ifs <;> simp_all
  ·
    norm_cast
    simp
    omega

private lemma U_equal
  [Zero α]
  [NeZero (k : ℕ)]
  {n : ℕ}
-- given
  (x : Fin (n * k) → α) :
-- imply
  have : Fact (n * k - n + n = n * k) := ⟨by have := Nat.le_mul_of_pos_right n (NeZero.pos k); omega⟩
  have : Fact ((⟨(n : ℤ), (↑x.length), (1 : ℤ)⟩ : Slice).length (n * k) = n * k - n) := ⟨by have := len_slice_from (n := n) (k := k) NeZero.one_le; simpa [Function.length]⟩
  U x = ((x[n:] : Fin (n * k - n) → α) ++ (0 : Fin n → α) : Fin (n * k) → α) := by
-- proof
  funext j
  unfold U
  have cast_apply {n m : ℕ} (h : n = m) (f : Fin n → α) (j : Fin m) (hj : (j : ℕ) < n) :
    cast (congrArg (fun t => Fin t → α) h) f j = f ⟨j, hj⟩ := by
    subst h
    rfl
  have hsum : n * k - n + n = n * k := by
    have : n ≤ n * k := Nat.le_mul_of_pos_right n (NeZero.one_le (n := k))
    omega
  have hjn : (j : ℕ) < n * k - n + n := by
    have := j.isLt
    omega
  have hslice : (⟨(n : ℤ), ↑x.length, (1 : ℤ)⟩ : Slice).length (n * k) = n * k - n := by
    have := len_slice_from (n := n) (k := k) (NeZero.one_le (n := k))
    simpa [Function.length] using this
  conv_rhs => erw [cast_apply hsum _ _ hjn]
  rw [GetAppend.eq.Ite_Get.fun]
  if h : (j : ℕ) < n * k - n then
    have hlt : (j : ℕ) < (⟨(n : ℤ), ↑x.length, (1 : ℤ)⟩ : Slice).length (n * k) := by
      rwa [hslice]
    have happ : (⟨(j : ℕ), hjn⟩ : Fin (n * k - n + n)).val < n * k - n := h
    rw [dite_eq_left happ]
    conv_rhs => erw [cast_apply hslice _ _ hlt]
    simp [Function.getSliceFin, Slice.indices]
    have hidx := GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0
      (a := (n : ℤ)) (b := (↑x.length : ℤ)) (N := n * k) (d := 1) (by decide)
      ⟨(j : ℕ), hlt⟩
    simp [Slice.Add_Mul_DivSub1Sign_2] at hidx
    have hpos : (j : ℕ) + n < n * k := by
      have := Nat.le_mul_of_pos_right n (NeZero.one_le (n := k))
      omega
    rw [dite_eq_left hpos]
    apply congrArg x
    apply Fin.ext
    simp at hidx ⊢
    have hsign := sign_nat n
    simp [hsign] at hidx
    convert hidx.symm using 1
    ·
      split_ifs at hidx ⊢; simp_all; omega
  else
    have happ : ¬ (⟨(j : ℕ), hjn⟩ : Fin (n * k - n + n)).val < n * k - n := h
    rw [dite_eq_right happ]
    have hnpos : ¬ (j : ℕ) + n < n * k := by
      have := Nat.le_mul_of_pos_right n (NeZero.one_le (n := k))
      have := j.isLt
      omega
    rw [dite_eq_right hnpos]
    rfl

/--
Equation (1) of [Shiv and Quirk, "Novel positional encodings to enable tree-based transformers"](https://proceedings.neurips.cc/paper/2019/hash/6e0917469214d8fbd8c517dcdc6b8dcf-Abstract.html) (NeurIPS 2019): `U Dᵢ = I`.
`D[i]` prepends the one-hot block of `i` and drops the last block of `x`, and `U` drops the first block and appends a zero block, so the two cancel when the last `n` entries of `x` are zero.
-/
@[path]
private lemma main
  [AddMonoidWithOne α]
  [NeZero (k : ℕ)]
  {n : ℕ}
  {x : Fin (n * k) → α}
-- given
  (i : Fin n)
  (h_tail : x[-n:] = 0) :
-- imply
  U (D[i] x) = x := by
-- proof
  have hD := D_equal i x
  have hU := U_equal (D[i] x)
  funext j
  unfold U
  simp only [getElem]
  if h : (j : ℕ) + n < n * k then
    rw [dite_eq_left h]
    unfold D
    have hnot : ¬ (j : ℕ) + n < n := by omega
    rw [dite_eq_right hnot]
    apply congrArg x
    apply Fin.ext
    simp
  else
    rw [dite_eq_right h]
    symm
    have hlen : (⟨(-(n : ℤ)), ((n * k : ℕ) : ℤ), (1 : ℤ)⟩ : Slice).length (n * k) = n := by
      simp [Slice.length, Slice.Add_Mul_DivSub1Sign_2, sign_nat]
      have hn : n ≤ n * k := Nat.le_mul_of_pos_right n (NeZero.one_le (n := k))
      split_ifs <;> simp_all
      all_goals
        try norm_cast
      all_goals
        try simp_all
      all_goals
        try omega
    have hn : n ≤ n * k := Nat.le_mul_of_pos_right n (NeZero.one_le (n := k))
    have hj := j.isLt
    have hlen' : (⟨(-(n : ℤ)), ↑x.length, (1 : ℤ)⟩ : Slice).length (n * k) = n := by
      simpa [Function.length] using hlen
    have ht : (j : ℕ) - (n * k - n) < (⟨(-(n : ℤ)), ↑x.length, (1 : ℤ)⟩ : Slice).length (n * k) := by
      rw [hlen']
      omega
    have hget := congrFun h_tail ⟨(j : ℕ) - (n * k - n), ht⟩
    simp [Function.getSliceFin, Slice.indices] at hget
    have hidx := GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0
      (a := (-(n : ℤ))) (b := (↑x.length : ℤ)) (N := n * k) (d := 1) (by decide)
      ⟨(j : ℕ) - (n * k - n), ht⟩
    simp [Slice.Add_Mul_DivSub1Sign_2, sign_nat] at hidx
    rw [← hget]
    apply congrArg x
    apply Fin.ext
    simp [Function.length] at hidx ⊢
    convert hidx.symm using 1
    ·
      split_ifs at hidx ⊢; simp_all; omega


-- created on 2026-12-18
