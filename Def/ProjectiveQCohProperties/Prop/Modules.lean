module
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Structure.ProjectiveQCohProperties.ZGradedModule.SES.FunctionCarrierS.FunctionCarrierS.Injective.Surjective.EqKer_Range
@[expose] public section
open CategoryTheory Limits AlgebraicGeometry
open ProjectiveQCohProperties

attribute [instance] ZGradedModule.instAddCommGroup ZGradedModule.instModule


/-- The grading shift `A(d)`: `A` viewed as a graded module with degrees shifted by `d`. -/
def ProjectiveQCohProperties.IsQCoh.{u} {X : Scheme.{u}} (ℱ : X.Modules) : Prop :=
  ℱ.IsQuasicoherent
