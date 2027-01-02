module
public import Mathlib.AlgebraicGeometry.Modules.Tilde
@[expose] public section


namespace QCohSheaves

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace in
/-- Predicate version of quasi-coherence for a sheaf of modules on a scheme. -/
def IsQuasicoherentSheaf.{u} {X : Scheme.{u}} (F : X.Modules) : Prop :=
  F.IsQuasicoherent

end QCohSheaves
