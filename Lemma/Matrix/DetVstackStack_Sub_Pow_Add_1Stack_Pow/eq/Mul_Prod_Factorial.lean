import Lemma.Matrix.DetVstack_Stack_MulPowS.eq.Mul_Prod_Factorial
open Matrix Nat


@[path]
private lemma main
  [NeZero (n : ℕ)]
  {r : ℝ} :
-- imply
  have : Fact (1 + (n - 1) = n) := ⟨Nat.add_sub_of_le (NeZero.one_le (n := n))⟩
  (Matrix.vstack (m := 1) (m' := n - 1)
    (([j < n] (1 - r ^ ((j : ℕ) + 1)) : Fin n → ℝ) : Fin 1 → Fin n → ℝ)
    ([i < n - 1] [j < n] ((j : ℝ) + 1) ^ ((i : ℕ) + 1)) : ℝ ^ (n × n)).det =
    (1 - r) ^ n * ∏ i < n, (i ! : ℝ) := by
-- proof
  intro _
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    set V := [i < k + 1] [j < k + 1] ((j : ℝ) + 1) ^ (i : ℕ) with hV
    set w : Fin (k + 1) → ℝ := fun j => r ^ ((j : ℕ) + 1) with hw
    refine Eq.trans (b := (V.updateRow 0 (V 0 + (-1 : ℝ) • w)).det) ?_ ?_
    ·
      apply congrArg Matrix.det
      rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (show 1 + (k + 1 - 1) = k + 1 by omega)]
      ext i j
      refine Fin.cases ?_ (fun i => ?_) i
      ·
        simp [hV, hw, Matrix.vstack]
        ring
      · simp [hV, hw, Matrix.vstack]
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    have : Fact (1 + (k + 1) = k + 1 + 1) := ⟨Nat.add_comm 1 (k + 1)⟩
    let N : ℝ ^ (k + 1 + 1 × k + 1 + 1) := Matrix.vstack (m := 1) (m' := k + 1)
      (([j < k + 1 + 1] r ^ (j : ℕ) : Fin (k + 1 + 1) → ℝ) : Fin 1 → Fin (k + 1 + 1) → ℝ)
      ([i < k + 1] [j < k + 1 + 1] (j : ℝ) ^ (i : ℕ))
    have hN : N.det = (1 - r) ^ (k + 1) * ∏ i < k + 1, (i ! : ℝ) := by
      simpa only [one_pow, mul_one, one_mul] using
        DetVstack_Stack_MulPowS.eq.Mul_Prod_Factorial (n := k + 1) (x₁ := 1) (x₂ := r)
    have hNdef : N = _ := CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.add_comm 1 (k + 1)) _
    have e0 : N.submatrix (Fin.succAbove 0) Fin.succ = V := by
      ext i j
      simp [hNdef, hV, Matrix.vstack]
    have e1 : N.submatrix (Fin.succAbove (Fin.succ 0)) Fin.succ = V.updateRow 0 w := by
      ext i j
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [hNdef, hV, hw, Matrix.vstack]
    have hrest : ∑ i : Fin k,
        (-1 : ℝ) ^ (i.succ.succ : ℕ) * N i.succ.succ 0 * (N.submatrix (Fin.succAbove i.succ.succ) Fin.succ).det = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [hNdef, Matrix.vstack]
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, hrest, e0, e1] at hN
    rw [← hN]
    simp [hNdef, Matrix.vstack]


-- created on 2020-10-14
-- updated on 2026-12-27
