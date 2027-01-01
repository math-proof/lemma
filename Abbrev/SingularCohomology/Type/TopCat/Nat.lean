module
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
@[expose] public section


namespace SingularCohomology

/-- The set of singular `n`-simplices in `X`: continuous maps `Δ^n → X`. -/
abbrev Sing (n : ℕ) (X : TopCat.{0}) : Type :=
  (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk n))

end SingularCohomology
