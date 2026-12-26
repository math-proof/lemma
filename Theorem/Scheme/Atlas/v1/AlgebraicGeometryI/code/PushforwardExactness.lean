module

public import Mathlib
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Algebra.Category.Grp.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.PushforwardExactness
public import Instance.PreservesFiniteLimits.SchemePushforward

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopCat PushforwardExactness


namespace PushforwardExactness

/--
[pushforward_affine_exact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PushforwardExactness.lean)
-/
public theorem pushforward_affine_exact
  {R S : Type v}
  [CommRing R]
  [CommRing S]
  {phi : R →+* S} :
-- imply
  PreservesFiniteLimits (ModuleCat.restrictScalars.{v} phi) ∧ PreservesFiniteColimits (ModuleCat.restrictScalars.{v} phi) :=
-- proof
  ⟨inferInstance, inferInstance⟩

end PushforwardExactness


-- created on 2026-10-23
