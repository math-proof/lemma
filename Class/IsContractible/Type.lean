module
public import Structure.v1.Atlas.GeometryOfManifolds.code.DifferentialForms
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds
public import Structure.GraphSetup.DFSMorphism_VF_P_VF₁.DFSMorphism_VF_P_VF₂.DFSMorphism_VF₁_VF₂.DFSMorphism_VF₁_VF_P.Nat.Nat.EqDimM₁DimM₂.All_EqPullback_Pullback.All_EqPullbackS
public import Theorem.v1.Atlas.GeometryOfManifolds.code.CompatibleComplexStructures
public import Class.v1.Atlas.GeometryOfManifolds.code.TangentBundleDFS
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Structure.v1.Atlas.GeometryOfManifolds.code.AlmostComplexManifolds
@[expose] public section
open DifferentialFormSpace SymplecticLinearAlgebra


/-- A typeclass witnessing that $S$ is **contractible**: it embeds into an ambient real vector
space and admits a basepoint together with a normalization retraction, providing the data to
build straight-line homotopies between any element and the basepoint. -/
class IsContractible (S : Type*) where
  point : S
  AmbientSpace : Type*
  ambientAddCommGroup : AddCommGroup AmbientSpace
  ambientModule : @Module ℝ AmbientSpace _ (ambientAddCommGroup.toAddCommMonoid)
  embed : S → AmbientSpace
  normalize : AmbientSpace → S
  normalize_embed : ∀ s, normalize (embed s) = s
