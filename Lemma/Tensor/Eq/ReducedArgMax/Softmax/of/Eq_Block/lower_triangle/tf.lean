import Lemma.Matrix.XEqSoftmaxAdd_Mul_InftyDivBandPartExp
open Matrix
open scoped Matrix


/-- The first index attaining the maximum of a hyperreal row. -/
noncomputable def Hyperreal.reducedArgMax [NeZero n] (x : Fin n → ℝ*) : Fin n := by
  refine Finset.min' (Finset.univ.filter fun i : Fin n => ∀ j : Fin n, x[j] ≤ x[i]) ?_
  obtain ⟨i, hi⟩ := Finite.exists_max x
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

open Hyperreal (reducedArgMax coe_lt_omega coe_neg coe_sub)

private lemma first_max
  [NeZero n]
-- given
  (x : Fin n → ℝ*) :
-- imply
  (∀ j : Fin n, x[j] ≤ x[reducedArgMax x]) ∧
    ∀ i : Fin n, (∀ j : Fin n, x[j] ≤ x[i]) → reducedArgMax x ≤ i := by
-- proof
  have h : reducedArgMax x ∈ Finset.univ.filter fun i : Fin n => ∀ j : Fin n, x[j] ≤ x[i] :=
    Finset.min'_mem _ _
  exact ⟨(Finset.mem_filter.mp h).2, fun i hi =>
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩

private lemma same_order
  [NeZero n]
  {x y : Fin n → ℝ*}
-- given
  (h : ∀ i j : Fin n, x[i] ≤ x[j] ↔ y[i] ≤ y[j]) :
-- imply
  reducedArgMax x = reducedArgMax y :=
-- proof
  le_antisymm ((first_max x).2 _ fun j => (h _ _).mpr ((first_max y).1 j))
    ((first_max y).2 _ fun j => (h _ _).mp ((first_max x).1 j))

private lemma argmax_softmax
  [NeZero n]
-- given
  (x : Fin n → ℝ*) :
-- imply
  reducedArgMax x.softmax = reducedArgMax x := by
-- proof
  have hs : (Exp.exp x).sum > 0 := by
    rw [Function.sum, finsum_eq_sum_of_fintype]
    exact Finset.sum_pos (fun j _ => x[j].exp_pos) Finset.univ_nonempty
  apply same_order
  intro i j
  exact (div_le_div_iff_of_pos_right hs).trans Hyperreal.exp_strictMono.le_iff_le

private lemma argmax_shift
  [NeZero n] [NeZero l]
  {p : Fin n → ℝ*} {q : Fin l → ℝ*} {i : Fin n}
-- given
  (h_p : ∀ j : Fin n, ∀ _ : p[i] ≤ p[j], ∃ k : Fin l, p[j] = q[k] ∧ j.val + l = i.val + 1 + k.val)
  (h_q : ∀ k : Fin l, ∀ _ : p[i] ≤ q[k], ∃ j : Fin n, q[k] = p[j] ∧ j.val + l = i.val + 1 + k.val) :
-- imply
  ((reducedArgMax p).val : ℤ) - i.val = ((reducedArgMax q).val : ℤ) - l + 1 := by
-- proof
  obtain ⟨k, hk, ek⟩ := h_p (reducedArgMax p) ((first_max p).1 i)
  obtain ⟨j, hj, ej⟩ := h_q (reducedArgMax q) (((first_max p).1 i).trans
    (hk.le.trans ((first_max q).1 k)))
  have h₁ := (first_max p).2 j fun a =>
    ((first_max p).1 a).trans (hk.le.trans (((first_max q).1 k).trans hj.le))
  have h₂ := (first_max q).2 k fun a =>
    ((first_max q).1 a).trans (hj.le.trans (((first_max p).1 j).trans hk.le))
  omega

/-- Each causal window ends at the diagonal. Left padding by negative infinity
preserves the first maximizing key, whose local offset is measured from the
last column of the window. -/
@[path]
private lemma main
  [NeZero (n : ℕ)] [NeZero (l : ℕ)]
-- given
  (A : ℝ ^ [n, n]) :
-- imply
  let z : ℝ* ^ [n, l] := [i < n][k < l]
    ((if h : l ≤ i.val + 1 + k.val then
        ↑(A[i][i.val + 1 + k.val - l]'(by omega))
      else -∞) - (A[i, (i + 1 - l : ℕ):i + 1].exp.sum.log : ℝ*))
  [i < n] (((reducedArgMax ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax[i]).val : ℤ) - i.val) =
    [i < n] (((reducedArgMax z[i]).val : ℤ) - l + 1) := by
-- proof
  intro z
  funext i
  let s := ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞) i
  let b (k : Fin l) : ℝ* :=
    if h : l ≤ i.val + 1 + k.val then
      ↑(A[i][i.val + 1 + k.val - l]'(by omega))
    else -∞
  have hl := NeZero.pos l
  have hs (j : Fin n) : s j =
      if i.val + 1 ≤ j.val + l ∧ j.val ≤ i.val then ↑(A i j) else ↑(A i j) - ∞ := by
    simp only [s, Matrix.add_apply, Matrix.mul_scalar_apply, Matrix.sub_apply,
      Matrix.band_part, Matrix.of_apply, Nat.cast_one, one_dvd, and_true]
    split <;> split <;> first | omega | simp [sub_eq_add_neg]
  have hd : s i = ↑(A i i) := by rw [hs, ite_eq_left (by omega)]
  have hz : reducedArgMax (z i) = reducedArgMax b := by
    apply same_order
    intro j k
    exact sub_le_sub_iff_right _
  change ((reducedArgMax s.softmax).val : ℤ) - i.val = ((reducedArgMax (z i)).val : ℤ) - l + 1
  rw [argmax_softmax, hz]
  have match_entry (j : Fin n) (k : Fin l) (h : j.val + l = i.val + 1 + k.val) :
    s j = b k := by
    rw [hs, ite_eq_left (by omega)]
    simp only [b, dite_eq_left (show l ≤ i.val + 1 + k.val by omega)]
    congr 2
    apply Fin.ext
    simp
    omega
  apply argmax_shift (p := s) (q := b) (i := i)
  ·
    intro j hj
    change s i ≤ s j at hj
    rw [hd, hs] at hj
    split at hj
    · exact ⟨⟨j.val + l - (i.val + 1), by omega⟩, match_entry _ _ (by simp; omega), by simp; omega⟩
    ·
      have h := coe_lt_omega (A i j - A i i)
      rw [coe_sub] at h
      exact False.elim (not_lt_of_ge hj (sub_lt_comm.mp h))
  ·
    intro k hk
    if h : l ≤ i.val + 1 + k.val then
      exact ⟨⟨i.val + 1 + k.val - l, by omega⟩, (match_entry _ _ (by simp; omega)).symm, by simp; omega⟩
    else
      change s i ≤ b k at hk
      simp only [hd, b, dite_eq_right h] at hk
      have h' := coe_lt_omega (-A i i)
      rw [coe_neg] at h'
      exact False.elim (not_lt_of_ge hk (neg_lt.mp h'))


-- created on 2021-12-16
-- updated on 2026-12-21
