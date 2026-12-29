module
public import Mathlib
@[expose] public section


namespace CupProduct

open CategoryTheory AlgebraicTopology Limits in
/-- The singular chain complex $C_*(S^m; \mathbb{Z})$ of the $m$-sphere with
integer coefficients, packaged as an object of `ChainComplex (ModuleCat ℤ) ℕ`. -/
noncomputable abbrev sphereChainZ (m : ℕ) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ((singularChainComplexFunctor.{0} (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.sphere.{0} m)

end CupProduct
