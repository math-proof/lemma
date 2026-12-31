import Lemma.Tensor.DotSoftmaxAdd_Mul_Infty.eq.Cast_Stack_Sum_Gather
import Lemma.Fin.SumFilter.eq.Sum
import Lemma.Finset.Sum.All_Imp_ImpEqModSub_Val.EqModSub_Val.LtVal_Add.Lt0
import Instance.Data.Vector.Basic.Dot
open Tensor
set_option maxHeartbeats 1000000

/--
Window form of the hyperreal masked softmax for the band \( i - l < j < i + u \): with \( \beta = \operatorname{relu}(i - l + 1) \) and \( \zeta = \min(n, i + u) \),
\[
\operatorname{softmax}(a + ([i - l < j < i + u] - 1)\infty)_i \, V_i \approx
\Bigl[ \sum_{t < \zeta - \beta} \frac{e^{a_{i, \beta + t}}}{\sum_{s < \zeta - \beta} e^{a_{i, \beta + s}}}\, v_{i, \beta + t, \ell} \Bigr]_\ell .
\]
-/
@[path]
private lemma window
  {n d l u : ℕ}
-- given
  (h_l : 0 < l)
  (h_u : 0 < u)
  (a : Fin n → Fin n → ℝ)
  (v : Fin n → Fin n → Fin d → ℝ)
  (i : Fin n) :
-- imply
  let Ξ : Tensor ℝ* [n, n] := [i < n] [j < n] (Bool.toNat (decide (((i.val : ℤ) < (j.val : ℤ) + l ∧ (j.val : ℤ) < (i.val : ℤ) + u))))
  let A : Tensor ℝ* [n, n] := ([i < n] [j < n] (a i j : Tensor ℝ []) : Tensor ℝ [n, n])
  let Vᵢ : Tensor ℝ [n, d] := [j < n] [s < d] (v i j s : Tensor ℝ [])
  ((A + (Ξ - 1) * ∞).softmax.get i) ⬝ᵥ (Vᵢ : Tensor ℝ* [n, d]) ≈
    ((([t < d] ((∑ j' : Fin (min n (i.val + u) - (i.val + 1 - l)),
        Real.exp (a i ⟨i.val + 1 - l + j', by have := j'.2; omega⟩) / (∑ k' : Fin (min n (i.val + u) - (i.val + 1 - l)), Real.exp (a i ⟨i.val + 1 - l + k', by have := k'.2; omega⟩)) *
          v i ⟨i.val + 1 - l + j', by have := j'.2; omega⟩ t : ℝ) : Tensor ℝ [])) : Tensor ℝ [d]) : Tensor ℝ* [d]) := by
-- proof
  intro Ξ A Vᵢ
  exact DotSoftmaxAdd_Mul_Infty.eq.Cast_Stack_Sum_Gather (fun i j => ((i.val : ℤ) < (j.val : ℤ) + l ∧ (j.val : ℤ) < (i.val : ℤ) + u)) a v
    (fun t : Fin (min n (i.val + u) - (i.val + 1 - l)) => (⟨i.val + 1 - l + t, by have := t.2; omega⟩ : Fin n))
    (fun i => ⟨i, ⟨by omega, by omega⟩⟩) i (fun g => Fin.SumFilter.eq.Sum.fun i l u g)

@[path]
private lemma ndarray_window
  [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {n d : ℕ}
-- given
  (a : Fin n → Fin n → ℝ)
  (v : Fin n → Fin n → Fin d → ℝ)
  (i : Fin n) :
-- imply
  let Ξ : NDArray ℝ* [n, n] := [i : n] [j : n] ((decide (((i.val : ℤ) < (j.val : ℤ) + l ∧ (j.val : ℤ) < (i.val : ℤ) + u)) : Bool).toNat)
  let A : NDArray ℝ* [n, n] := ([i : n] [j : n] (a i j : NDArray ℝ []) : NDArray ℝ [n, n])
  let Vᵢ : NDArray ℝ [n, d] := [j : n] [s : d] (v i j s : NDArray ℝ [])
  ((A + (Ξ - 1) * ∞).softmax.get i) ⬝ᵥ (Vᵢ : NDArray ℝ* [n, d]) ≈
    (([t : d] ((∑ j' : Fin (n ⊓ (i.val + u) - (i.val + 1 - l)),
        Real.exp (a i ⟨i.val + 1 - l + j', by have := j'.2; omega⟩) / (∑ k' : Fin (n ⊓ (i.val + u) - (i.val + 1 - l)), Real.exp (a i ⟨i.val + 1 - l + k', by have := k'.2; omega⟩)) * v i ⟨i.val + 1 - l + j', by have := j'.2; omega⟩ t : ℝ) : NDArray ℝ []) : NDArray ℝ [d]) : NDArray ℝ* [d]) := by
-- proof
  intro Ξ A Vᵢ
  have := NeZero.pos l
  have := NeZero.pos u
  exact DotSoftmaxAdd_Mul_Infty.eq.Cast_Stack_Sum_Gather.ndarray (i := i) (P := fun i j => ((i.val : ℤ) < (j.val : ℤ) + l ∧ (j.val : ℤ) < (i.val : ℤ) + u))
    (δ := fun t : Fin (n ⊓ (i.val + u) - (i.val + 1 - l)) => (⟨i.val + 1 - l + t, by have := t.2; omega⟩ : Fin n))
    a v (fun i => ⟨i, ⟨by omega, by omega⟩⟩) (fun g => Fin.SumFilter.eq.Sum.fun i l u g)

/--
Dilated window form of the hyperreal masked softmax for the band \( i - l < j < i + u \), \( d \mid j - i \): the unmasked entries of row \( i \) are \( b + m d \) for \( m < \lceil (\min(n, i + u) - b) / d \rceil \), and
\[
\operatorname{softmax}(a + ([\ldots] - 1)\infty)_i \, V_i \approx
\Bigl[ \sum_{m} \frac{e^{a_{i, b + m d}}}{\sum_{m'} e^{a_{i, b + m' d}}}\, v_{i, b + m d, \ell} \Bigr]_\ell .
\]
-/
@[path]
private lemma dilated
  {n d_v l u d b : ℕ}
-- given
  (h_l : 0 < l)
  (h_u : 0 < u)
  (hd : 0 < d)
  (a : Fin n → Fin n → ℝ)
  (v : Fin n → Fin n → Fin d_v → ℝ)
  (i : Fin n)
  (hb1 : (i.val : ℤ) < b + l)
  (hb2 : ((b : ℤ) - i.val) % d = 0)
  (hb3 : ∀ j : ℕ, ((i.val : ℤ) < j + l) → (((j : ℤ) - i.val) % d = 0) → b ≤ j) :
-- imply
  let Ξ : Tensor ℝ* [n, n] := [i < n] [j < n] (Bool.toNat (decide (((i.val : ℤ) < (j.val : ℤ) + l ∧ (j.val : ℤ) < (i.val : ℤ) + u ∧ ((j.val : ℤ) - (i.val : ℤ)) % d = 0))))
  let A : Tensor ℝ* [n, n] := ([i < n] [j < n] (a i j : Tensor ℝ []) : Tensor ℝ [n, n])
  let Vᵢ : Tensor ℝ [n, d_v] := [j < n] [s < d_v] (v i j s : Tensor ℝ [])
  ((A + (Ξ - 1) * ∞).softmax.get i) ⬝ᵥ (Vᵢ : Tensor ℝ* [n, d_v]) ≈
    ((([t < d_v] ((∑ m : Fin ((min n (i.val + u) - b + d - 1) / d),
        Real.exp (a i ⟨b + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 hd m.2; omega⟩) / (∑ m' : Fin ((min n (i.val + u) - b + d - 1) / d), Real.exp (a i ⟨b + m' * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 hd m'.2; omega⟩)) *
          v i ⟨b + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 hd m.2; omega⟩ t : ℝ) : Tensor ℝ [])) : Tensor ℝ [d_v]) : Tensor ℝ* [d_v]) := by
-- proof
  intro Ξ A Vᵢ
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  exact DotSoftmaxAdd_Mul_Infty.eq.Cast_Stack_Sum_Gather (fun i j => ((i.val : ℤ) < (j.val : ℤ) + l ∧ (j.val : ℤ) < (i.val : ℤ) + u ∧ ((j.val : ℤ) - (i.val : ℤ)) % d = 0)) a v
    (fun m : Fin ((min n (i.val + u) - b + d - 1) / d) => (⟨b + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 hd m.2; omega⟩ : Fin n))
    (fun i => ⟨i, ⟨by omega, by omega, by simp⟩⟩) i (fun g => Finset.Sum.All_Imp_ImpEqModSub_Val.EqModSub_Val.LtVal_Add.Lt0 (u := u) (h_b1 := hb1) (h_b2 := hb2) (h_b3 := hb3) (g := g))

@[path]
private lemma ndarray_dilated
  [NeZero (l : ℕ)] [NeZero (u : ℕ)] [NeZero (d : ℕ)]
  {n d_v b : ℕ}
  {i : Fin n}
-- given
  (a : Fin n → Fin n → ℝ)
  (v : Fin n → Fin n → Fin d_v → ℝ)
  (h_b1 : (i.val : ℤ) < b + l)
  (h_b2 : ((b : ℤ) - i.val) % d = 0)
  (h_b3 : ∀ j : ℕ, ((i.val : ℤ) < j + l) → (((j : ℤ) - i.val) % d = 0) → b ≤ j) :
-- imply
  let Ξ : NDArray ℝ* [n, n] := [i : n] [j : n] ((decide (((i.val : ℤ) < (j.val : ℤ) + l ∧ (j.val : ℤ) < (i.val : ℤ) + u ∧ ((j.val : ℤ) - (i.val : ℤ)) % d = 0)) : Bool).toNat)
  let A : NDArray ℝ* [n, n] := ([i : n] [j : n] (a i j : NDArray ℝ []) : NDArray ℝ [n, n])
  let Vᵢ : NDArray ℝ [n, d_v] := [j : n] [s : d_v] (v i j s : NDArray ℝ [])
  ((A + (Ξ - 1) * ∞).softmax.get i) ⬝ᵥ (Vᵢ : NDArray ℝ* [n, d_v]) ≈
    (([t : d_v] ((∑ m : Fin ((n ⊓ (i.val + u) - b + d - 1) / d),
        Real.exp (a i ⟨b + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 (NeZero.pos d) m.2; omega⟩) / (∑ m' : Fin ((n ⊓ (i.val + u) - b + d - 1) / d), Real.exp (a i ⟨b + m' * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 (NeZero.pos d) m'.2; omega⟩)) * v i ⟨b + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 (NeZero.pos d) m.2; omega⟩ t : ℝ) : NDArray ℝ []) : NDArray ℝ [d_v]) : NDArray ℝ* [d_v]) := by
-- proof
  intro Ξ A Vᵢ
  have := NeZero.pos l
  have := NeZero.pos u
  exact DotSoftmaxAdd_Mul_Infty.eq.Cast_Stack_Sum_Gather.ndarray (i := i) (P := fun i j => ((i.val : ℤ) < (j.val : ℤ) + l ∧ (j.val : ℤ) < (i.val : ℤ) + u ∧ ((j.val : ℤ) - (i.val : ℤ)) % d = 0))
    (δ := fun m : Fin ((n ⊓ (i.val + u) - b + d - 1) / d) => (⟨b + m * d, by have := Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 (NeZero.pos d) m.2; omega⟩ : Fin n))
    a v (fun i => ⟨i, ⟨by omega, by omega, by simp⟩⟩) (fun g => Finset.Sum.All_Imp_ImpEqModSub_Val.EqModSub_Val.LtVal_Add.Lt0 (u := u) (h_b1 := h_b1) (h_b2 := h_b2) (h_b3 := h_b3) (g := g))


-- created on 2026-10-01
-- updated on 2026-12-31
