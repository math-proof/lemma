module
public import Instance.RowStochastic.Mul
@[expose] public section


instance smat_pow_is_smat {S : Type u} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) [RowStochastic P] (n : ℕ) : RowStochastic (P ^ n) := by
  induction n with
  | zero =>
    refine ⟨fun i => ⟨?_, ?_⟩⟩
    · intro j
      by_cases h : i = j
      · subst h; simp
      · simp [Matrix.one_apply_ne h]
    · simp [Matrix.one_apply]
  | succ n ih =>
    have := ih
    simpa [pow_succ] using smat_mul_smat_is_smat (P ^ n) P
