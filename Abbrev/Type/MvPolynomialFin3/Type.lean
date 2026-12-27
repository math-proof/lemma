module
public import Mathlib.RingTheory.Nullstellensatz
@[expose] public section


/-- An alternative model of the function field of `Z(f)` as the fraction
field of the quotient ring `k[x, y, z] / (f)`. -/
abbrev functionFieldFrac (k : Type*) [Field k]
    (f : MvPolynomial (Fin 3) k) [Fact (Irreducible f)] :=
  FractionRing (MvPolynomial (Fin 3) k ⧸ Ideal.span ({f} : Set (MvPolynomial (Fin 3) k)))
