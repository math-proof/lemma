module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.v1.Atlas.AlgebraicGeometryI.code.PushforwardExactAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PushforwardExactAffine
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[restrictScalars_exact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PushforwardExactAffine.lean)
-/
@[path]
private lemma main
  {R S : Type v}
  [CommRing R]
  [CommRing S]
  {φ : R →+* S} :
-- imply
  PreservesFiniteLimits (ModuleCat.restrictScalars.{v} φ) ∧ PreservesFiniteColimits (ModuleCat.restrictScalars.{v} φ) :=
-- proof
  ⟨inferInstance, inferInstance⟩


-- created on 2026-10-23
-- updated on 2026-12-30