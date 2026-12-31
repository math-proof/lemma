module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.Lec21Chevalley
open PrimeSpectrum Topology
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[fiberDimGeInImage_eq_inter](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec21Chevalley.lean)
-/
@[path]
private lemma main
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  {d : ℕ} :
-- imply
  fiberDimGeInImage (A := A) d = Set.range (PrimeSpectrum.comap (algebraMap B A)) ∩ fiberDimGe (A := A) (d : WithBot ℕ∞) := by
-- proof
  ext q
  simp [fiberDimGeInImage, fiberDimGe, Set.mem_inter_iff, Set.mem_setOf_eq]


/--
[fiberDimGeInImage_eq_inter](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec21Chevalley.lean)
-/
public abbrev fiberDimGeInImage_eq_inter := @_root_.main

/--
[chevalley_thm21_2_part1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec21Chevalley.lean)
-/
@[path]
private lemma chevalley_thm21_2_part1_path
  {B A : Type*}
  [CommRing B]
  [CommRing A]
  [IsNoetherianRing B]
  [Algebra B A]
  [Algebra.FiniteType B A] :
-- imply
  IsConstructible (Set.range (PrimeSpectrum.comap (algebraMap B A))) := by
-- proof
  have hfp : (algebraMap B A).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.of_finiteType.mp ‹Algebra.FiniteType B A›)
  exact PrimeSpectrum.isConstructible_range_comap hfp


-- created on 2026-10-23
-- updated on 2026-12-30