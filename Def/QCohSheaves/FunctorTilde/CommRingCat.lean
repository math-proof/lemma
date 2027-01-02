module
public import Mathlib.AlgebraicGeometry.Modules.Tilde
@[expose] public section


namespace QCohSheaves

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace in
/-- The adjunction `tilde ⊣ Γ` between modules over `R` and sheaves of modules
on `Spec R`. -/
noncomputable def tilde_gamma_adjunction.{u} (R : CommRingCat.{u}) :
    tilde.functor R ⊣ moduleSpecΓFunctor :=
  tilde.adjunction

end QCohSheaves
