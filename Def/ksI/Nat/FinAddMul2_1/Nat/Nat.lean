module
public import Abbrev.Analysis.Calculus.KolmogorovSuperposition
@[expose] public section


/-- Left end of good interval `k` of family `q`, clamped into `I`. -/
noncomputable def ksRep (n N : ℕ) (q : Fin (2 * n + 1)) (k : ℕ) : ksI :=
  Set.projIcc 0 1 zero_le_one
    (((k : ℝ) * (2 * (n : ℝ) + 1) + (q.val : ℝ) - 2 * (n : ℝ)) / (N : ℝ))
