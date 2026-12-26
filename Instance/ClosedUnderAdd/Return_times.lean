module
public import Theorem.Probability.Process.StochasticProcessTypes
public import Def.Probability.Process.StochasticProcessTypes
@[expose] public section


instance return_times_closedUnderAdd {S : Type u} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) [RowStochastic P] (i : S) :
    ClosedUnderAdd (return_times P i) where
  closed_under_add a b ha hb := by
    simp only [return_times, Set.mem_ofPred_eq] at ha hb ⊢
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨by linarith, ?_⟩
    calc
      _ < (P ^ a) i i * (P ^ b) i i := mul_pos ha2 hb2
      _ ≤ (P ^ (a + b)) i i :=
          (get_pow_add_ge_mul_get_s_pow (P := P) a b i i i).le
