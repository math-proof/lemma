import Lemma.Tensor.DotSoftmaxAdd_Mul_Infty.eq.Cast_Stack_Sum_Band
import Lemma.Int.Lt_Add.et.EqModSub.et.All_Imp_ImpEqModSub.Eq_Max_ModAddSub.Dvd_Sub_1.Gt_0
open Tensor
set_option maxHeartbeats 1000000

private lemma sc_ext {x y : ℝ} (h : x = y) : (x : Tensor ℝ []) = (y : Tensor ℝ []) := by rw [h]

private lemma ndarray_sc_ext
  {x y : ℝ}
-- given
  (h : x = y) :
-- imply
  (x : NDArray ℝ []) = (y : NDArray ℝ []) := by
-- proof
  rw [h]

@[path]
private lemma main
  {n l u d d_z : ℕ}
  {β : Fin n → ℕ}
  {A : Fin n → Fin n → ℝ}
  {V : Fin n → Fin d_z → ℝ}
-- given
  (h_d : 0 < d)
  (h_dl : (d : ℤ) ∣ (l : ℤ) - 1)
  (h_β : ∀ i : Fin n, (β i : ℤ) = max ((i.val : ℤ) - l + 1) (((i.val : ℤ) - l + 1) % d))
  (h_l : 0 < l)
  (h_u : 0 < u)
  (i : Fin n) :
-- imply
  let Ξ : Tensor ℝ* [n, n] := [i < n] [j < n] (Bool.toNat (decide ((i.val : ℤ) < (j.val : ℤ) + l ∧ (j.val : ℤ) < (i.val : ℤ) + u ∧ ((j.val : ℤ) - (i.val : ℤ)) % d = 0)))
  let A₀ : Tensor ℝ* [n, n] := ([i < n] [j < n] ((A i j : ℝ) : Tensor ℝ []) : Tensor ℝ [n, n])
  let Vᵢ : Tensor ℝ [n, d_z] := [j < n] [t < d_z] ((V j t : ℝ) : Tensor ℝ [])
  ((A₀ + (Ξ - 1) * ∞).softmax.get i) ⬝ᵥ (Vᵢ : Tensor ℝ* [n, d_z]) ≈
    ((([t < d_z] ((∑ m : Fin ((min n (i.val + u) - β i + d - 1) / d), Real.exp (A i ⟨β i + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 h_d m.2; omega⟩) / (∑ m' : Fin ((min n (i.val + u) - β i + d - 1) / d), Real.exp (A i ⟨β i + m' * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 h_d m'.2; omega⟩)) * V ⟨β i + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 h_d m.2; omega⟩ t : ℝ) : Tensor ℝ [])) : Tensor ℝ [d_z]) : Tensor ℝ* [d_z]) := by
-- proof
  intro Ξ A₀ Vᵢ
  obtain ⟨hb1, hb2, hb3⟩ := Int.Lt_Add.et.EqModSub.et.All_Imp_ImpEqModSub.Eq_Max_ModAddSub.Dvd_Sub_1.Gt_0 h_d h_dl (h_β i)
  have h_main := DotSoftmaxAdd_Mul_Infty.eq.Cast_Stack_Sum_Band.dilated h_l h_u h_d (fun i j => A i j) (fun i j t => V j t) i hb1 hb2 hb3
  exact h_main

@[path]
private lemma ndarray
  [NeZero (l : ℕ)] [NeZero (u : ℕ)] [NeZero (d : ℕ)]
  {n d_z : ℕ}
  {β : Fin n → ℕ}
  {A : Fin n → Fin n → ℝ}
  {V : Fin n → Fin d_z → ℝ}
-- given
  (h_dl : (d : ℤ) ∣ (l : ℤ) - 1)
  (h_β : ∀ i : Fin n, (β[i] : ℤ) = ((i.val : ℤ) - l + 1) ⊔ ((i.val : ℤ) - l + 1) % d)
  (i : Fin n) :
-- imply
  let Ξ : NDArray ℝ* [n, n] := [i : n] [j : n] ((decide ((i.val : ℤ) < (j.val : ℤ) + l ∧ (j.val : ℤ) < (i.val : ℤ) + u ∧ ((j.val : ℤ) - (i.val : ℤ)) % d = 0) : Bool).toNat)
  let A₀ : NDArray ℝ* [n, n] := ([i : n] [j : n] ((A i j : ℝ) : NDArray ℝ []) : NDArray ℝ [n, n])
  let Vᵢ : NDArray ℝ [n, d_z] := [j : n] [t : d_z] ((V j t : ℝ) : NDArray ℝ [])
  ((A₀ + (Ξ - 1) * ∞).softmax.get i) ⬝ᵥ (Vᵢ : NDArray ℝ* [n, d_z]) ≈
    (([t : d_z] ((∑ m : Fin ((n ⊓ (i.val + u) - β[i] + d - 1) / d), Real.exp (A i ⟨β[i] + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 (NeZero.pos d) m.2; omega⟩) / (∑ m' : Fin ((n ⊓ (i.val + u) - β[i] + d - 1) / d), Real.exp (A i ⟨β[i] + m' * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 (NeZero.pos d) m'.2; omega⟩)) * V ⟨β[i] + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 (NeZero.pos d) m.2; omega⟩ t : ℝ) : NDArray ℝ []) : NDArray ℝ [d_z]) : NDArray ℝ* [d_z]) := by
-- proof
  intro Ξ A₀ Vᵢ
  obtain ⟨h_b1, h_b2, h_b3⟩ := Int.Lt_Add.et.EqModSub.et.All_Imp_ImpEqModSub.Eq_Max_ModAddSub.Dvd_Sub_1.Gt_0 (NeZero.pos d) h_dl (h_β i)
  exact DotSoftmaxAdd_Mul_Infty.eq.Cast_Stack_Sum_Band.ndarray_dilated (l := l) (u := u) (d := d) (i := i) (b := β[i]) (fun i j => A i j) (fun i j t => V j t) h_b1 h_b2 h_b3

@[path]
private lemma bert
  {n l u d d_z : ℕ}
  {β : Fin n → ℕ}
  {Q K V : Fin n → Fin d_z → ℝ}
-- given
  (h_d : 0 < d)
  (h_dl : (d : ℤ) ∣ (l : ℤ) - 1)
  (h_β : ∀ i : Fin n, (β i : ℤ) = max ((i.val : ℤ) - l + 1) (((i.val : ℤ) - l + 1) % d))
  (h_l : 0 < l)
  (h_u : 0 < u)
  (i : Fin n) :
-- imply
  let Ξ : Tensor ℝ* [n, n] := [i < n] [j < n] (Bool.toNat (decide ((i.val : ℤ) < (j.val : ℤ) + l ∧ (j.val : ℤ) < (i.val : ℤ) + u ∧ ((j.val : ℤ) - (i.val : ℤ)) % d = 0)))
  let A₀ : Tensor ℝ* [n, n] := ([i < n] [j < n] (((∑ s, Q i s * K j s) / √(d_z : ℝ) : ℝ) : Tensor ℝ []) : Tensor ℝ [n, n])
  let Vᵢ : Tensor ℝ [n, d_z] := [j < n] [t < d_z] ((V j t : ℝ) : Tensor ℝ [])
  ((A₀ + (Ξ - 1) * ∞).softmax.get i) ⬝ᵥ (Vᵢ : Tensor ℝ* [n, d_z]) ≈
    ((([t < d_z] ((∑ m : Fin ((min n (i.val + u) - β i + d - 1) / d), Real.exp ((∑ s, Q i s * K ⟨β i + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 h_d m.2; omega⟩ s) / √(d_z : ℝ)) / (∑ m' : Fin ((min n (i.val + u) - β i + d - 1) / d), Real.exp ((∑ s, Q i s * K ⟨β i + m' * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 h_d m'.2; omega⟩ s) / √(d_z : ℝ))) * V ⟨β i + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 h_d m.2; omega⟩ t : ℝ) : Tensor ℝ [])) : Tensor ℝ [d_z]) : Tensor ℝ* [d_z]) := by
-- proof
  intro Ξ A₀ Vᵢ
  obtain ⟨hb1, hb2, hb3⟩ := Int.Lt_Add.et.EqModSub.et.All_Imp_ImpEqModSub.Eq_Max_ModAddSub.Dvd_Sub_1.Gt_0 h_d h_dl (h_β i)
  have h_main := DotSoftmaxAdd_Mul_Infty.eq.Cast_Stack_Sum_Band.dilated h_l h_u h_d (fun i j => (∑ s, Q i s * K j s) / √(d_z : ℝ)) (fun i j t => V j t) i hb1 hb2 hb3
  exact h_main

@[path]
private lemma ndarray_bert
  [NeZero (l : ℕ)] [NeZero (u : ℕ)] [NeZero (d : ℕ)]
  {n d_z : ℕ}
  {β : Fin n → ℕ}
  {Q K V : Fin n → Fin d_z → ℝ}
-- given
  (h_dl : (d : ℤ) ∣ (l : ℤ) - 1)
  (h_β : ∀ i : Fin n, (β[i] : ℤ) = ((i.val : ℤ) - l + 1) ⊔ ((i.val : ℤ) - l + 1) % d)
  (i : Fin n) :
-- imply
  let Ξ : NDArray ℝ* [n, n] := [i : n] [j : n] ((decide ((i.val : ℤ) < (j.val : ℤ) + l ∧ (j.val : ℤ) < (i.val : ℤ) + u ∧ ((j.val : ℤ) - (i.val : ℤ)) % d = 0) : Bool).toNat)
  let A₀ : NDArray ℝ* [n, n] := ([i : n] [j : n] ((∑ s, Q i s * K j s / √(d_z : ℝ) : ℝ) : NDArray ℝ []) : NDArray ℝ [n, n])
  let Vᵢ : NDArray ℝ [n, d_z] := [j : n] [t : d_z] ((V j t : ℝ) : NDArray ℝ [])
  ((A₀ + (Ξ - 1) * ∞).softmax.get i) ⬝ᵥ (Vᵢ : NDArray ℝ* [n, d_z]) ≈
    (([t : d_z] ((∑ m : Fin ((n ⊓ (i.val + u) - β[i] + d - 1) / d), Real.exp ((∑ s, Q i s * K ⟨β[i] + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 (NeZero.pos d) m.2; omega⟩ s) / √(d_z : ℝ)) / (∑ m' : Fin ((n ⊓ (i.val + u) - β[i] + d - 1) / d), Real.exp ((∑ s, Q i s * K ⟨β[i] + m' * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 (NeZero.pos d) m'.2; omega⟩ s) / √(d_z : ℝ))) * V ⟨β[i] + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 (NeZero.pos d) m.2; omega⟩ t : ℝ) : NDArray ℝ []) : NDArray ℝ [d_z]) : NDArray ℝ* [d_z]) := by
-- proof
  have scale (i j : Fin n) := ndarray_sc_ext ((Finset.univ : Finset (Fin d_z)).sum_div (fun s => Q i s * K j s) √(d_z : ℝ))
  have h := congrArg (NDArray.Stack n) (funext fun i => congrArg (NDArray.Stack n) (funext (scale i)))
  rw [← h]
  exact ndarray (A := fun i j => (∑ s, Q i s * K j s) / √(d_z : ℝ)) (V := V) (u := u) h_dl h_β i

alias Tensor.Eq.Dot.Softmax.of.Eq_Max.Eq_Min.band_part_mask.dilated := main
alias Tensor.Eq.Dot.Softmax.of.Eq_Max.Eq_Min.band_part_mask.dilated.bert := bert


-- created on 2026-09-27
-- updated on 2027-01-01
