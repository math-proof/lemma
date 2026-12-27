import Lemma.Tensor.SoftmaxAdd_Mul_Infty.eq.Cast_Stack_Ite_Block
open Tensor


/--
Hyperreal masked softmax (py: `softmax(A + (Ξ - 1) * oo)` with the block mask `Ξ`): the masked entries are exactly `0`,
the unmasked ones carry the given weights, with every row having an unmasked entry.
-/
@[path]
private lemma main
  {n l d : ℕ}
  {Q K : Fin n → Fin d → ℝ}
  {W : Fin d → Fin d → ℝ}
  {H : Fin n → ℝ}
  {z : Fin n → ℤ → ℝ}
-- given
  (h_l : l ≥ 1)
  (h : ∀ i j : Fin n, ((i.val : ℤ) - l < (j.val : ℤ) ∧ (j.val : ℤ) ≤ i.val) → z i ((j.val : ℤ) - i.val + ((l : ℤ) - 1)) = ((∑ s, ∑ t, Q i s * W s t * K j t) + if i = j then H[i] else 0) - Real.log (∑ k ∈ Finset.univ.filter (fun k : Fin n => ((i.val : ℤ) - l < (k.val : ℤ) ∧ (k.val : ℤ) ≤ i.val)), Real.exp ((∑ s, ∑ t, Q i s * W s t * K k t) + if i = k then H[i] else 0))) :
-- imply
  let Ξ : Tensor ℝ* [n, n] := [i < n] [j < n] ((decide ((i.val : ℤ) - l < (j.val : ℤ) ∧ (j.val : ℤ) ≤ i.val) : Bool).toNat)
  let A : Tensor ℝ* [n, n] := ([i < n] [j < n] (((∑ s, ∑ t, Q i s * W s t * K j t) + if i = j then H[i] else 0 : ℝ) : Tensor ℝ []) : Tensor ℝ [n, n])
  (A + (Ξ - 1) * ∞).softmax ≈
    (([i < n] [j < n] ((if ((i.val : ℤ) - l < (j.val : ℤ) ∧ (j.val : ℤ) ≤ i.val) then Real.exp (z i ((j.val : ℤ) - i.val + ((l : ℤ) - 1))) else 0 : ℝ) : Tensor ℝ []) : Tensor ℝ [n, n]) : Tensor ℝ* [n, n]) := by
-- proof
  have h_l_pos := h_l
  exact SoftmaxAdd_Mul_Infty.eq.Cast_Stack_Ite_Block.log (n := n) (m := n) (P := fun i j => ((i.val : ℤ) - l < (j.val : ℤ) ∧ (j.val : ℤ) ≤ i.val)) (a := fun i j => ((∑ s, ∑ t, Q i s * W s t * K j t) + if i = j then H[i] else 0 : ℝ)) (z := fun i j => z i ((j.val : ℤ) - i.val + ((l : ℤ) - 1))) (fun i => ⟨i, by omega⟩) h

@[path]
private lemma ndarray
  {n l d : ℕ}
  {Q K : Fin n → Fin d → ℝ}
  {W : Fin d → Fin d → ℝ}
  {H : Fin n → ℝ}
  {z : Fin n → ℤ → ℝ}
-- given
  (h_l : l ≥ 1)
  (h : ∀ i j : Fin n, ((i.val : ℤ) - l < (j.val : ℤ) ∧ (j.val : ℤ) ≤ i.val) → z i ((j.val : ℤ) - i.val + ((l : ℤ) - 1)) = ((∑ s, ∑ t, Q i s * W s t * K j t) + if i = j then H[i] else 0) - Real.log (∑ k ∈ Finset.univ.filter (fun k : Fin n => ((i.val : ℤ) - l < (k.val : ℤ) ∧ (k.val : ℤ) ≤ i.val)), Real.exp ((∑ s, ∑ t, Q i s * W s t * K k t) + if i = k then H[i] else 0))) :
-- imply
  let Ξ : NDArray ℝ* [n, n] := [i : n] [j : n] ((decide ((i.val : ℤ) - l < (j.val : ℤ) ∧ (j.val : ℤ) ≤ i.val) : Bool).toNat)
  let A : NDArray ℝ* [n, n] := ([i : n] [j : n] (((∑ s, ∑ t, Q i s * W s t * K j t) + if i = j then H[i] else 0 : ℝ) : NDArray ℝ []) : NDArray ℝ [n, n])
  (A + (Ξ - 1) * ∞).softmax ≈
    (([i : n] [j : n] ((if ((i.val : ℤ) - l < (j.val : ℤ) ∧ (j.val : ℤ) ≤ i.val) then Real.exp (z i ((j.val : ℤ) - i.val + ((l : ℤ) - 1))) else 0 : ℝ) : NDArray ℝ []) : NDArray ℝ [n, n]) : NDArray ℝ* [n, n]) := by
-- proof
  have : ∀ i : Fin n, ∃ j : Fin n, ((i.val : ℤ) - l < (j.val : ℤ) ∧ (j.val : ℤ) ≤ i.val) := by
    intro i
    refine ⟨i, ?_⟩
    have := h_l
    omega
  exact SoftmaxAdd_Mul_Infty.eq.Cast_Stack_Ite_Block.ndarray_log (n := n) (m := n)
    (P := fun i j => ((i.val : ℤ) - l < (j.val : ℤ) ∧ (j.val : ℤ) ≤ i.val))
    (a := fun i j => ((∑ s, ∑ t, Q i s * W s t * K j t) + if i = j then H[i] else 0 : ℝ))
    (z := fun i j => z i ((j.val : ℤ) - i.val + ((l : ℤ) - 1))) this h


-- created on 2026-09-27
-- updated on 2026-12-27
