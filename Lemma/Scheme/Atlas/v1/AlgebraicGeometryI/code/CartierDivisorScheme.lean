module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.CartierDivisorScheme.Part3
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite CartierDivisorScheme
public section


/--
[structureUnitsSubgroup_mono](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CartierDivisorScheme.lean)
-/
@[path]
private lemma main
  {X : Scheme.{u}} [IsIntegral X]
  {U V : X.Opens} [Nonempty U] [Nonempty V]
-- given
  (h : V ≤ U) :
-- imply
  structureUnitsSubgroup X U ≤ structureUnitsSubgroup X V := by
-- proof
  intro x hx
  simp only [structureUnitsSubgroup, MonoidHom.mem_range] at hx ⊢
  obtain ⟨φ, hφ⟩ := hx
  refine ⟨Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom φ, ?_⟩
  rw [← hφ]; ext
  simp only [structureUnitsToFunctionFieldUnits, Units.coe_map, MonoidHom.coe_ofClass,
    RingHom.toMonoidHom_eq_coe]
  rw [← CommRingCat.comp_apply]
  refine congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom ?_)) φ.val
  unfold Scheme.germToFunctionField
  rw [TopCat.Presheaf.germ_res]


lemma CartierDivisorScheme.structureUnitsSubgroup_mono
  {X : Scheme.{u}} [IsIntegral X]
  {U V : X.Opens} [Nonempty U] [Nonempty V]
-- given
  (h : V ≤ U) :
-- imply
  structureUnitsSubgroup X U ≤ structureUnitsSubgroup X V :=
-- proof
  main h


-- created on 2026-10-23
