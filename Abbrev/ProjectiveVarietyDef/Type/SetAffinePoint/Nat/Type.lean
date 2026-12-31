module
public import Def.v1.Atlas.ArithmeticGeometry.code.ProjectiveVarieties.Part4
@[expose] public section


namespace ProjectiveVarietyDef

/-- Coordinate ring of $V \subseteq \overline{k}^N$: the quotient
$\overline{k}[X_1, \ldots, X_N] / I(V)$. -/
noncomputable abbrev coordinateRing' (k : Type*) [Field k] (N : ℕ) (V : Set (AffinePoint k N)) :=
  MvPolynomial (Fin N) (AlgebraicClosure k) ⧸ vanishingIdeal' k N V

end ProjectiveVarietyDef
