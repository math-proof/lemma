module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Algebra.Category.Grp.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.PushforwardExactness
public import Instance.PreservesFiniteLimits.SchemePushforward
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopCat PushforwardExactness
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[pushforward_affine_exact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PushforwardExactness.lean)
-/
@[path]
private lemma main
  {R S : Type v}
  [CommRing R]
  [CommRing S]
  {phi : R →+* S} :
-- imply
  PreservesFiniteLimits (ModuleCat.restrictScalars.{v} phi) ∧ PreservesFiniteColimits (ModuleCat.restrictScalars.{v} phi) :=
-- proof
  ⟨inferInstance, inferInstance⟩


-- created on 2026-10-23
-- updated on 2026-12-30