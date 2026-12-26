import Lemma.Tensor.SoftmaxAdd_Mul_Infty.eq.Cast_Stack_Ite_Div_Sum
open Tensor Hyperreal


private lemma sc_ext
  {x y : ℝ}
-- given
  (h : x = y) :
-- imply
  (x : Tensor ℝ []) = (y : Tensor ℝ []) := by
-- proof
  rw [h]

private lemma ndarray_sc_ext
  {x y : ℝ}
-- given
  (h : x = y) :
-- imply
  (x : NDArray ℝ []) = (y : NDArray ℝ []) := by
-- proof
  rw [h]

/--
Block form of the hyperreal masked softmax, as used by the banded (`upper_triangle`, `lower_triangle`, ...) lemmas.
For logits \( a_{ij} \in \mathbb{R} \), a mask \( P \) leaving every row at least one unmasked entry, and
weights \( w_{ij} \) which on the unmasked entries are \( e^{a_{ij}} / \sum_{k : P_{ik}} e^{a_{ik}} \):
\[
\operatorname{softmax}(a + ([P] - 1)\infty) \approx \bigl[ [P_{ij}]\, w_{ij} \bigr]_{ij}.
\]
-/
@[path]
private lemma main
  {n m : ℕ}
  {P : Fin n → Fin m → Prop} [∀ i j, Decidable (P i j)]
  {a w : Fin n → Fin m → ℝ}
-- given
  (h_ne : ∀ i : Fin n, ∃ j : Fin m, P i j)
  (h : ∀ i j, P i j → w i j = Real.exp (a i j) / ∑ k ∈ Finset.univ.filter (fun k => P i k), Real.exp (a i k)) :
-- imply
  let Ξ : Tensor ℝ* [n, m] := [i < n] [j < m] (Bool.toNat (decide (P i j)))
  let A : Tensor ℝ* [n, m] := ([i < n] [j < m] (a i j : Tensor ℝ []) : Tensor ℝ [n, m])
  (A + (Ξ - 1) * ∞).softmax ≈
    (([i < n] [j < m] (((if P i j then w i j else 0 : ℝ) : Tensor ℝ [])) : Tensor ℝ [n, m]) : Tensor ℝ* [n, m]) := by
-- proof
  intro Ξ A
  have h0 := SoftmaxAdd_Mul_Infty.eq.Cast_Stack_Ite_Div_Sum (p := fun i j => decide (P i j)) (fun i => by
    obtain ⟨j, hj⟩ := h_ne i
    exact ⟨j, by simpa using hj⟩) a
  refine h0.trans (Tensor.XEq.of.Eq ?_)
  congr 1
  congr 1
  funext i
  congr 1
  funext j
  apply sc_ext
  if hp : P i j then
    simp only [hp, decide_true, ite_true]
    rw [h i j hp, Finset.sum_filter]
    simp
  else
    simp [hp]

@[path]
private lemma ndarray
  {n m : ℕ}
  {P : Fin n → Fin m → Prop} [∀ i j, Decidable (P i j)]
  {a w : Fin n → Fin m → ℝ}
-- given
  (h_ne : ∀ i : Fin n, ∃ j : Fin m, P i j)
  (h : ∀ i j, P i j → w i j = Real.exp (a i j) / ∑ k ∈ Finset.univ.filter (fun k => P i k), Real.exp (a i k)) :
-- imply
  let Ξ : NDArray ℝ* [n, m] := [i : n] [j : m] (Bool.toNat (decide (P i j)))
  let A : NDArray ℝ* [n, m] := ([i : n] [j : m] (a i j : NDArray ℝ []) : NDArray ℝ [n, m])
  (A + (Ξ - 1) * ∞).softmax ≈
    (([i : n] [j : m] ((if P i j then w i j else 0 : ℝ) : NDArray ℝ []) : NDArray ℝ [n, m]) : NDArray ℝ* [n, m]) := by
-- proof
  intro Ξ A
  have h_dec (i : Fin n) : ∃ j : Fin m, decide (P i j) = true := by
    obtain ⟨j, hj⟩ := h_ne i
    exact ⟨j, by simpa using hj⟩
  have h0 := SoftmaxAdd_Mul_Infty.eq.Cast_Stack_Ite_Div_Sum.ndarray (p := fun i j => decide (P i j)) h_dec a
  refine h0.trans (XEq.of.Eq.ndarray ?_)
  congr 1
  congr 1
  funext i
  congr 1
  funext j
  apply ndarray_sc_ext
  if hp : P i j then
    simp only [hp, decide_true, ite_true]
    rw [h i j hp, Finset.sum_filter]
    simp
  else
    simp [hp]

/--
Log form of `main`: the weights are given through \( z_{ij} = a_{ij} - \log \sum_{k : P_{ik}} e^{a_{ik}} \) on the unmasked entries, so that
\[
\operatorname{softmax}(a + ([P] - 1)\infty) \approx \bigl[ [P_{ij}]\, e^{z_{ij}} \bigr]_{ij}.
\]
-/
@[path]
private lemma log
  {n m : ℕ}
  {P : Fin n → Fin m → Prop} [∀ i j, Decidable (P i j)]
  {a z : Fin n → Fin m → ℝ}
-- given
  (h_ne : ∀ i : Fin n, ∃ j : Fin m, P i j)
  (h : ∀ i j, P i j → z i j = a i j - Real.log (∑ k ∈ Finset.univ.filter (fun k => P i k), Real.exp (a i k))) :
-- imply
  let Ξ : Tensor ℝ* [n, m] := [i < n] [j < m] (Bool.toNat (decide (P i j)))
  let A : Tensor ℝ* [n, m] := ([i < n] [j < m] (a i j : Tensor ℝ []) : Tensor ℝ [n, m])
  (A + (Ξ - 1) * ∞).softmax ≈
    (([i < n] [j < m] (((if P i j then Real.exp (z i j) else 0 : ℝ) : Tensor ℝ [])) : Tensor ℝ [n, m]) : Tensor ℝ* [n, m]) := by
-- proof
  have hpos : ∀ i j, P i j → 0 < ∑ k ∈ Finset.univ.filter (fun k => P i k), Real.exp (a i k) := by
    intro i j hp
    exact Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩⟩
  apply main (w := fun i j => Real.exp (z i j))
  ·
    exact h_ne
  ·
    intro i j hp
    rw [h i j hp, Real.exp_sub, Real.exp_log (hpos i j hp)]

@[path]
private lemma ndarray_log
  {n m : ℕ}
  {P : Fin n → Fin m → Prop} [∀ i j, Decidable (P i j)]
  {a z : Fin n → Fin m → ℝ}
-- given
  (h_ne : ∀ i : Fin n, ∃ j : Fin m, P i j)
  (h : ∀ i j, P i j → z i j = a i j - Real.log (∑ k ∈ Finset.univ.filter (fun k => P i k), Real.exp (a i k))) :
-- imply
  let Ξ : NDArray ℝ* [n, m] := [i : n] [j : m] (Bool.toNat (decide (P i j)))
  let A : NDArray ℝ* [n, m] := ([i : n] [j : m] (a i j : NDArray ℝ []) : NDArray ℝ [n, m])
  (A + (Ξ - 1) * ∞).softmax ≈
    (([i : n] [j : m] ((if P i j then Real.exp (z i j) else 0 : ℝ) : NDArray ℝ []) : NDArray ℝ [n, m]) : NDArray ℝ* [n, m]) := by
-- proof
  have hpos : ∀ i j, P i j → 0 < ∑ k ∈ Finset.univ.filter (fun k => P i k), Real.exp (a i k) := by
    intro i j hp
    exact Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩⟩
  apply ndarray (w := fun i j => Real.exp (z i j))
  ·
    exact h_ne
  ·
    intro i j hp
    rw [h i j hp, Real.exp_sub, Real.exp_log (hpos i j hp)]


-- created on 2026-10-01
-- updated on 2026-12-26
