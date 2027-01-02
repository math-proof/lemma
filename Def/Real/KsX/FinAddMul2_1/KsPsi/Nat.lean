module
public import Abbrev.Analysis.Calculus.KolmogorovSuperposition
@[expose] public section


/-- Inner sum of family `q` at `x`. -/
noncomputable def kolmogorovInner (n : ℕ) (ψ : ksPsi n)
    (q : Fin (2 * n + 1)) (x : ksX n) : ℝ :=
  ∑ p, ψ q p (x p)
