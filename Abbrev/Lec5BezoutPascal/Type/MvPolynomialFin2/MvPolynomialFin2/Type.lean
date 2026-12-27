module
public import Mathlib.LinearAlgebra.Eigenspace.Basic
@[expose] public section


namespace Lec5BezoutPascal

/-- The coordinate ring of the intersection scheme of two affine plane curves `V(f)` and `V(g)`:
the quotient `k[x, y] / (f, g)`. -/
abbrev CurveQuotient (k : Type*) [Field k] (f g : MvPolynomial (Fin 2) k) :=
  MvPolynomial (Fin 2) k ⧸ (Ideal.span {f, g})

end Lec5BezoutPascal
