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
private lemma compact
  {n d_z : ℕ}
  {l u d : ℕ}
  {β : Fin n → ℕ}
  {Q K V : Fin n → Fin d_z → ℝ}
  {K' V' : Fin n → Fin n → Fin d_z → ℝ}
  {K'' V'' : Fin n → ℕ → Fin d_z → ℝ}
  {c : ℤ}
  {wK wV : ℤ → Fin d_z → ℝ}
-- given
  (h_d : 0 < d)
  (h_dl : (d : ℤ) ∣ (l : ℤ) - 1)
  (h_β : ∀ i : Fin n, (β i : ℤ) = max ((i.val : ℤ) - l + 1) (((i.val : ℤ) - l + 1) % d))
  (h₀ : ∀ i j t, K' i j t = wK (c + max (-c) (min ((j.val : ℤ) - i.val) c)) t)
  (h₁ : ∀ i j t, V' i j t = wV (c + max (-c) (min ((j.val : ℤ) - i.val) c)) t)
  (h₂ : ∀ (i : Fin n) (m : ℕ) t, K'' i m t = wK (c + max (-c) (min (((m * d : ℕ) : ℤ) - i.val + (β i : ℤ)) c)) t)
  (h₃ : ∀ (i : Fin n) (m : ℕ) t, V'' i m t = wV (c + max (-c) (min (((m * d : ℕ) : ℤ) - i.val + (β i : ℤ)) c)) t)
  (h_l : 0 < l)
  (h_u : 0 < u)
  (i : Fin n) :
-- imply
  let Ξ : Tensor ℝ* [n, n] := [i < n] [j < n] (Bool.toNat (decide ((i.val : ℤ) < (j.val : ℤ) + l ∧ (j.val : ℤ) < (i.val : ℤ) + u ∧ ((j.val : ℤ) - (i.val : ℤ)) % d = 0)))
  let A₀ : Tensor ℝ* [n, n] := ([i < n] [j < n] ((((∑ t, Q i t * (K j t + K' i j t)) / √(d_z : ℝ)) : ℝ) : Tensor ℝ []) : Tensor ℝ [n, n])
  let Vᵢ : Tensor ℝ [n, d_z] := [j < n] [s < d_z] ((V j s + V' i j s : ℝ) : Tensor ℝ [])
  ((A₀ + (Ξ - 1) * ∞).softmax.get i) ⬝ᵥ (Vᵢ : Tensor ℝ* [n, d_z]) ≈
    ((([s < d_z] ((∑ m : Fin ((min n (i.val + u) - β i + d - 1) / d), Real.exp ((∑ t, Q i t * (K ⟨β i + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 h_d m.2; omega⟩ t + K'' i m t)) / √(d_z : ℝ)) / (∑ m' : Fin ((min n (i.val + u) - β i + d - 1) / d), Real.exp ((∑ t, Q i t * (K ⟨β i + m' * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 h_d m'.2; omega⟩ t + K'' i m' t)) / √(d_z : ℝ))) * (V ⟨β i + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 h_d m.2; omega⟩ s + V'' i m s) : ℝ) : Tensor ℝ [])) : Tensor ℝ [d_z]) : Tensor ℝ* [d_z]) := by
-- proof
  intro Ξ A₀ Vᵢ
  obtain ⟨hb1, hb2, hb3⟩ := Int.Lt_Add.et.EqModSub.et.All_Imp_ImpEqModSub.Eq_Max_ModAddSub.Dvd_Sub_1.Gt_0 h_d h_dl (h_β i)
  have h_main := DotSoftmaxAdd_Mul_Infty.eq.Cast_Stack_Sum_Band.dilated h_l h_u h_d (fun i j => ((∑ t, Q i t * (K j t + K' i j t)) / √(d_z : ℝ))) (fun i j s => V j s + V' i j s) i hb1 hb2 hb3
  refine h_main.trans (Tensor.XEq.of.Eq ?_)
  congr 1
  congr 1
  funext s
  apply sc_ext
  have e : ∀ x : ℕ, (((β i + x : ℕ) : ℤ) - i.val) = (x : ℤ) - i.val + (β i : ℤ) :=
    fun x => by push_cast; ring
  simp only [h₀, h₁, h₂, h₃, e]

@[path]
private lemma ndarray_compact
  [NeZero (l : ℕ)] [NeZero (u : ℕ)] [NeZero (d : ℕ)]
  {n d_z : ℕ}
  {β : Fin n → ℕ}
  {Q K V : Fin n → Fin d_z → ℝ}
  {K' V' : Fin n → Fin n → Fin d_z → ℝ}
  {K'' V'' : Fin n → ℕ → Fin d_z → ℝ}
  {c : ℤ}
  {«w^K» «w^V» : ℤ → Fin d_z → ℝ}
-- given
  (h_dl : (d : ℤ) ∣ (l : ℤ) - 1)
  (h_β : ∀ i : Fin n, (β[i] : ℤ) = ((i.val : ℤ) - l + 1) ⊔ ((i.val : ℤ) - l + 1) % d)
  (h₀ : ∀ i j t, K' i j t = «w^K» (c + max (-c) (min ((j.val : ℤ) - i.val) c)) t)
  (h₁ : ∀ i j t, V' i j t = «w^V» (c + max (-c) (min ((j.val : ℤ) - i.val) c)) t)
  (h₂ : ∀ (i : Fin n) (m : ℕ) t, K'' i m t = «w^K» (c + max (-c) (min (((m * d : ℕ) : ℤ) - i.val + (β[i] : ℤ)) c)) t)
  (h₃ : ∀ (i : Fin n) (m : ℕ) t, V'' i m t = «w^V» (c + max (-c) (min (((m * d : ℕ) : ℤ) - i.val + (β[i] : ℤ)) c)) t)
  (i : Fin n) :
-- imply
  let Ξ : NDArray ℝ* [n, n] := [i : n] [j : n] ((decide ((i.val : ℤ) < (j.val : ℤ) + l ∧ (j.val : ℤ) < (i.val : ℤ) + u ∧ ((j.val : ℤ) - (i.val : ℤ)) % d = 0) : Bool).toNat)
  let A₀ : NDArray ℝ* [n, n] := ([i : n] [j : n] (((∑ t, Q i t * (K j t + K' i j t)) / √(d_z : ℝ) : ℝ) : NDArray ℝ []) : NDArray ℝ [n, n])
  let Vᵢ : NDArray ℝ [n, d_z] := [j : n] [s : d_z] ((V j s + V' i j s : ℝ) : NDArray ℝ [])
  ((A₀ + (Ξ - 1) * ∞).softmax.get i) ⬝ᵥ (Vᵢ : NDArray ℝ* [n, d_z]) ≈
    (([s : d_z] ((∑ m : Fin ((n ⊓ (i.val + u) - β[i] + d - 1) / d), Real.exp ((∑ t, Q i t * (K ⟨β[i] + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 (NeZero.pos d) m.2; omega⟩ t + K'' i m t)) / √(d_z : ℝ)) / (∑ m' : Fin ((n ⊓ (i.val + u) - β[i] + d - 1) / d), Real.exp ((∑ t, Q i t * (K ⟨β[i] + m' * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 (NeZero.pos d) m'.2; omega⟩ t + K'' i m' t)) / √(d_z : ℝ))) * (V ⟨β[i] + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 (NeZero.pos d) m.2; omega⟩ s + V'' i m s) : ℝ) : NDArray ℝ []) : NDArray ℝ [d_z]) : NDArray ℝ* [d_z]) := by
-- proof
  intro Ξ A₀ Vᵢ
  obtain ⟨h_b1, h_b2, h_b3⟩ := Int.Lt_Add.et.EqModSub.et.All_Imp_ImpEqModSub.Eq_Max_ModAddSub.Dvd_Sub_1.Gt_0 (NeZero.pos d) h_dl (h_β i)
  have h_main := DotSoftmaxAdd_Mul_Infty.eq.Cast_Stack_Sum_Band.ndarray_dilated (l := l) (u := u) (d := d) (i := i) (b := β[i]) (fun i j => ((∑ t, Q i t * (K j t + K' i j t)) / √(d_z : ℝ))) (fun i j s => V j s + V' i j s) h_b1 h_b2 h_b3
  refine h_main.trans (XEq.of.Eq.ndarray ?_)
  congr 1
  congr 1
  funext s
  apply ndarray_sc_ext
  have e : ∀ x : ℕ, ((β[i] + x : ℕ) : ℤ) - i.val = (x : ℤ) - i.val + (β[i] : ℤ) :=
    fun x => by push_cast; ring
  simp only [h₀, h₁, h₂, h₃, e]

@[path]
private lemma main
  {n d_z : ℕ}
  {l u d : ℕ}
  {β : Fin n → ℕ}
  {Q K V : Fin n → Fin d_z → ℝ}
  {K' V' : Fin n → Fin n → Fin d_z → ℝ}
  {K'' V'' : Fin n → ℕ → Fin d_z → ℝ}
  {c : ℤ}
  {wK wV : ℤ → Fin d_z → ℝ}
-- given
  (h_d : 0 < d)
  (h_dl : (d : ℤ) ∣ (l : ℤ) - 1)
  (h_β : ∀ i : Fin n, (β i : ℤ) = max ((i.val : ℤ) - l + 1) (((i.val : ℤ) - l + 1) % d))
  (h₀ : ∀ i j t, K' i j t = wK (c + max (-c) (min ((j.val : ℤ) - i.val) c)) t)
  (h₁ : ∀ i j t, V' i j t = wV (c + max (-c) (min ((j.val : ℤ) - i.val) c)) t)
  (h₂ : ∀ (i : Fin n) (j : ℕ) t, K'' i j t = wK (c + max (-c) (min ((j : ℤ) - i.val + (β i : ℤ)) c)) t)
  (h₃ : ∀ (i : Fin n) (j : ℕ) t, V'' i j t = wV (c + max (-c) (min ((j : ℤ) - i.val + (β i : ℤ)) c)) t)
  (h_l : 0 < l)
  (h_u : 0 < u)
  (i : Fin n) :
-- imply
  let Ξ : Tensor ℝ* [n, n] := [i < n] [j < n] (Bool.toNat (decide ((i.val : ℤ) < (j.val : ℤ) + l ∧ (j.val : ℤ) < (i.val : ℤ) + u ∧ ((j.val : ℤ) - (i.val : ℤ)) % d = 0)))
  let A₀ : Tensor ℝ* [n, n] := ([i < n] [j < n] ((((∑ t, Q i t * (K j t + K' i j t)) / √(d_z : ℝ)) : ℝ) : Tensor ℝ []) : Tensor ℝ [n, n])
  let Vᵢ : Tensor ℝ [n, d_z] := [j < n] [s < d_z] ((V j s + V' i j s : ℝ) : Tensor ℝ [])
  ((A₀ + (Ξ - 1) * ∞).softmax.get i) ⬝ᵥ (Vᵢ : Tensor ℝ* [n, d_z]) ≈
    ((([s < d_z] ((∑ m : Fin ((min n (i.val + u) - β i + d - 1) / d), Real.exp ((∑ t, Q i t * (K ⟨β i + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 h_d m.2; omega⟩ t + K'' i (m * d) t)) / √(d_z : ℝ)) / (∑ m' : Fin ((min n (i.val + u) - β i + d - 1) / d), Real.exp ((∑ t, Q i t * (K ⟨β i + m' * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 h_d m'.2; omega⟩ t + K'' i (m' * d) t)) / √(d_z : ℝ))) * (V ⟨β i + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 h_d m.2; omega⟩ s + V'' i (m * d) s) : ℝ) : Tensor ℝ [])) : Tensor ℝ [d_z]) : Tensor ℝ* [d_z]) := by
-- proof
  intro Ξ A₀ Vᵢ
  obtain ⟨hb1, hb2, hb3⟩ := Int.Lt_Add.et.EqModSub.et.All_Imp_ImpEqModSub.Eq_Max_ModAddSub.Dvd_Sub_1.Gt_0 h_d h_dl (h_β i)
  have h_main := DotSoftmaxAdd_Mul_Infty.eq.Cast_Stack_Sum_Band.dilated h_l h_u h_d (fun i j => ((∑ t, Q i t * (K j t + K' i j t)) / √(d_z : ℝ))) (fun i j s => V j s + V' i j s) i hb1 hb2 hb3
  refine h_main.trans (Tensor.XEq.of.Eq ?_)
  congr 1
  congr 1
  funext s
  apply sc_ext
  have e : ∀ x : ℕ, (((β i + x : ℕ) : ℤ) - i.val) = (x : ℤ) - i.val + (β i : ℤ) :=
    fun x => by push_cast; ring
  simp only [h₀, h₁, h₂, h₃, e]

@[path]
private lemma ndarray
  [NeZero (l : ℕ)] [NeZero (u : ℕ)] [NeZero (d : ℕ)]
  {n d_z : ℕ}
  {β : Fin n → ℕ}
  {Q K V : Fin n → Fin d_z → ℝ}
  {K' V' : Fin n → Fin n → Fin d_z → ℝ}
  {K'' V'' : Fin n → ℕ → Fin d_z → ℝ}
  {c : ℤ}
  {«w^K» «w^V» : ℤ → Fin d_z → ℝ}
-- given
  (h_dl : (d : ℤ) ∣ (l : ℤ) - 1)
  (h_β : ∀ i : Fin n, (β[i] : ℤ) = ((i.val : ℤ) - l + 1) ⊔ ((i.val : ℤ) - l + 1) % d)
  (h₀ : ∀ i j t, K' i j t = «w^K» (c + max (-c) (min ((j.val : ℤ) - i.val) c)) t)
  (h₁ : ∀ i j t, V' i j t = «w^V» (c + max (-c) (min ((j.val : ℤ) - i.val) c)) t)
  (h₂ : ∀ (i : Fin n) (j : ℕ) t, K'' i j t = «w^K» (c + max (-c) (min ((j : ℤ) - i.val + (β[i] : ℤ)) c)) t)
  (h₃ : ∀ (i : Fin n) (j : ℕ) t, V'' i j t = «w^V» (c + max (-c) (min ((j : ℤ) - i.val + (β[i] : ℤ)) c)) t)
  (i : Fin n) :
-- imply
  let Ξ : NDArray ℝ* [n, n] := [i : n] [j : n] ((decide ((i.val : ℤ) < (j.val : ℤ) + l ∧ (j.val : ℤ) < (i.val : ℤ) + u ∧ ((j.val : ℤ) - (i.val : ℤ)) % d = 0) : Bool).toNat)
  let A₀ : NDArray ℝ* [n, n] := ([i : n] [j : n] (((∑ t, Q i t * (K j t + K' i j t)) / √(d_z : ℝ) : ℝ) : NDArray ℝ []) : NDArray ℝ [n, n])
  let Vᵢ : NDArray ℝ [n, d_z] := [j : n] [s : d_z] ((V j s + V' i j s : ℝ) : NDArray ℝ [])
  ((A₀ + (Ξ - 1) * ∞).softmax.get i) ⬝ᵥ (Vᵢ : NDArray ℝ* [n, d_z]) ≈
    (([s : d_z] ((∑ m : Fin ((n ⊓ (i.val + u) - β[i] + d - 1) / d), Real.exp ((∑ t, Q i t * (K ⟨β[i] + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 (NeZero.pos d) m.2; omega⟩ t + K'' i (m * d) t)) / √(d_z : ℝ)) / (∑ m' : Fin ((n ⊓ (i.val + u) - β[i] + d - 1) / d), Real.exp ((∑ t, Q i t * (K ⟨β[i] + m' * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 (NeZero.pos d) m'.2; omega⟩ t + K'' i (m' * d) t)) / √(d_z : ℝ))) * (V ⟨β[i] + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 (NeZero.pos d) m.2; omega⟩ s + V'' i (m * d) s) : ℝ) : NDArray ℝ []) : NDArray ℝ [d_z]) : NDArray ℝ* [d_z]) := by
-- proof
  intro Ξ A₀ Vᵢ
  obtain ⟨h_b1, h_b2, h_b3⟩ := Int.Lt_Add.et.EqModSub.et.All_Imp_ImpEqModSub.Eq_Max_ModAddSub.Dvd_Sub_1.Gt_0 (NeZero.pos d) h_dl (h_β i)
  have h_main := DotSoftmaxAdd_Mul_Infty.eq.Cast_Stack_Sum_Band.ndarray_dilated (l := l) (u := u) (d := d) (i := i) (b := β[i]) (fun i j => ((∑ t, Q i t * (K j t + K' i j t)) / √(d_z : ℝ))) (fun i j s => V j s + V' i j s) h_b1 h_b2 h_b3
  refine h_main.trans (XEq.of.Eq.ndarray ?_)
  congr 1
  congr 1
  funext s
  apply ndarray_sc_ext
  have e : ∀ x : ℕ, ((β[i] + x : ℕ) : ℤ) - i.val = (x : ℤ) - i.val + (β[i] : ℤ) :=
    fun x => by push_cast; ring
  simp only [h₀, h₁, h₂, h₃, e]

alias Tensor.EqSoftmax.of.Eq_Max.Eq_Min.Eq_Clip.Eq_Clip.Eq_Clip.Eq_Clip.bert.position_representation.relative.band_part_mask.dilated.compact := compact
alias Tensor.EqSoftmax.of.Eq_Max.Eq_Min.Eq_Clip.Eq_Clip.Eq_Clip.Eq_Clip.bert.position_representation.relative.band_part_mask.dilated := main


-- created on 2026-09-27
-- updated on 2027-01-01
