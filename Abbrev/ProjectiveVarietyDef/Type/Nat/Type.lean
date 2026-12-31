module
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
@[expose] public section


namespace ProjectiveVarietyDef

/-- Affine $N$-space over $\overline{k}$: tuples $(x_1, \ldots, x_N) \in
\overline{k}^N$. -/
abbrev AffinePoint (k : Type*) [Field k] (N : ℕ) : Type _ := Fin N → AlgebraicClosure k

end ProjectiveVarietyDef
