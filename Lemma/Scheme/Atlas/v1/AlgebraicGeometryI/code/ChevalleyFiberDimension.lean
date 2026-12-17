module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.ChevalleyFiberDimension.Part2
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open PrimeSpectrum Topology ChevalleyFiberDim


/--
[fiberKrullDim_generic_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ChevalleyFiberDimension.lean)
-/
@[path]
private lemma main
  [CommRing B]
  [CommRing A]
  [IsDomain B]
  [Algebra B A] :
-- imply
  fiberKrullDim (A := A) (ChevalleyFiberDim.genericPoint B) = ringKrullDim A := by
-- proof
  unfold fiberKrullDim ChevalleyFiberDim.genericPoint
  exact RingEquiv.ringKrullDim
    ((Ideal.quotEquivOfEq (Ideal.map_bot (f := algebraMap B A))).trans
      (RingEquiv.quotientBot A))

/--
[fiber_nontrivial_of_in_image](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ChevalleyFiberDimension.lean)
-/
@[path]
private lemma fiber_nontrivial_of_in_image_aux
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  {q : PrimeSpectrum B}
-- given
  (h : q ∈ Set.range (PrimeSpectrum.comap (algebraMap B A))) :
-- imply
  Nontrivial (A ⧸ (q.asIdeal.map (algebraMap B A))) := by
-- proof
  obtain ⟨p, hp⟩ := h
  have hle : q.asIdeal.map (algebraMap B A) ≤ p.asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    show b ∈ (PrimeSpectrum.comap (algebraMap B A) p).asIdeal
    rwa [hp]
  have : Nontrivial (A ⧸ p.asIdeal) :=
    Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top p.isPrime)
  exact (Ideal.Quotient.factor_surjective hle).nontrivial

/--
[fiber_dim_usc_image_constructible](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ChevalleyFiberDimension.lean)
-/
@[path]
private lemma fiber_dim_usc_image_constructible_aux
  [CommRing B]
  [CommRing A]
  [IsNoetherianRing B]
  [Algebra B A]
  [Algebra.FiniteType B A] :
-- imply
  IsConstructible (Set.range (PrimeSpectrum.comap (algebraMap B A))) :=
-- proof
  isConstructible_range_comap
    (RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.of_finiteType.mp ‹_›))

/--
[fiberKrullDim_anti](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ChevalleyFiberDimension.lean)
-/
@[path]
private lemma fiberKrullDim_anti_aux
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  {q q' : PrimeSpectrum B}
-- given
  (h : q.asIdeal ≤ q'.asIdeal) :
-- imply
  fiberKrullDim (A := A) q' ≤ fiberKrullDim (A := A) q :=
-- proof
  ringKrullDim_le_of_surjective
    (Ideal.Quotient.factor (Ideal.map_mono h))
    (Ideal.Quotient.factor_surjective (Ideal.map_mono h))

/--
[fiberKrullDim_le_generic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ChevalleyFiberDimension.lean)
-/
@[path]
private lemma fiberKrullDim_le_generic_aux
  [CommRing B]
  [CommRing A]
  [IsDomain B]
  [Algebra B A]
  {q : PrimeSpectrum B} :
-- imply
  fiberKrullDim (A := A) q ≤ fiberKrullDim (A := A) (ChevalleyFiberDim.genericPoint B) :=
-- proof
  fiberKrullDim_anti_aux bot_le

/--
[Lemma33Data.fiber_nontrivial](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ChevalleyFiberDimension.lean)
-/
@[path]
private lemma lemma33Data_fiber_nontrivial_aux
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  {L : Lemma33Data B A}
  {q : PrimeSpectrum B}
-- given
  (h : q ∈ (↑(basicOpen L.b) : Set (PrimeSpectrum B))) :
-- imply
  Nontrivial (A ⧸ (q.asIdeal.map (algebraMap B A))) :=
-- proof
  fiber_nontrivial_of_in_image_aux (L.basicOpen_sub_image h)

/--
[Lemma33Data.fiberKrullDim_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ChevalleyFiberDimension.lean)
-/
@[path]
private lemma lemma33Data_fiberKrullDim_nonneg_aux
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  {L : Lemma33Data B A}
  {q : PrimeSpectrum B}
-- given
  (h : q ∈ (↑(basicOpen L.b) : Set (PrimeSpectrum B))) :
-- imply
  (0 : WithBot ℕ∞) ≤ fiberKrullDim (A := A) q :=
-- proof
  @ringKrullDim_nonneg_of_nontrivial _ _ (lemma33Data_fiber_nontrivial_aux h)

/--
[fiberDimGeInImage_eq_inter](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ChevalleyFiberDimension.lean)
-/
@[path]
private lemma fiberDimGeInImage_eq_inter_aux
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  {d : ℕ} :
-- imply
  fiberDimGeInImage (A := A) d = Set.range (PrimeSpectrum.comap (algebraMap B A)) ∩ fiberDimGe (A := A) (d : WithBot ℕ∞) := by
-- proof
  ext q
  simp [fiberDimGeInImage, fiberDimGe, Set.mem_inter_iff]

/--
[flat_morphism_isOpenMap](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ChevalleyFiberDimension.lean)
-/
@[path]
private lemma flat_morphism_isOpenMap_aux
  [CommRing B]
  [CommRing A]
  [IsNoetherianRing B]
  [Algebra B A]
  [Algebra.FiniteType B A]
  [Module.Flat B A] :
-- imply
  IsOpenMap (PrimeSpectrum.comap (algebraMap B A)) := by
-- proof
  have : Algebra.FinitePresentation B A := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  exact isOpenMap_comap_of_hasGoingDown_of_finitePresentation

/--
[chevalley_thm21_2_part1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ChevalleyFiberDimension.lean)
-/
@[path]
private lemma chevalley_thm21_2_part1_aux
  [CommRing B]
  [CommRing A]
  [IsNoetherianRing B]
  [Algebra B A]
  [Algebra.FiniteType B A] :
-- imply
  IsConstructible (Set.range (PrimeSpectrum.comap (algebraMap B A))) :=
-- proof
  fiber_dim_usc_image_constructible_aux


public abbrev ChevalleyFiberDim.fiberKrullDim_generic_eq
  {B A : Type*}
  [CommRing B]
  [CommRing A]
  [IsDomain B]
  [Algebra B A] :
  fiberKrullDim (A := A) (genericPoint B) = ringKrullDim A :=
  main

public abbrev ChevalleyFiberDim.fiber_nontrivial_of_in_image
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  {q : PrimeSpectrum B}
  (hq : q ∈ Set.range (PrimeSpectrum.comap (algebraMap B A))) :
  Nontrivial (A ⧸ (q.asIdeal.map (algebraMap B A))) :=
  fiber_nontrivial_of_in_image_aux hq

public abbrev ChevalleyFiberDim.fiber_dim_usc_image_constructible
  {B A : Type*}
  [CommRing B]
  [CommRing A]
  [IsNoetherianRing B]
  [Algebra B A]
  [Algebra.FiniteType B A] :
  IsConstructible (Set.range (PrimeSpectrum.comap (algebraMap B A))) :=
  fiber_dim_usc_image_constructible_aux

public abbrev ChevalleyFiberDim.fiberKrullDim_anti
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  {q q' : PrimeSpectrum B}
  (hle : q.asIdeal ≤ q'.asIdeal) :
  fiberKrullDim (A := A) q' ≤ fiberKrullDim (A := A) q :=
  fiberKrullDim_anti_aux hle

public abbrev ChevalleyFiberDim.fiberKrullDim_le_generic
  [CommRing B]
  [CommRing A]
  [IsDomain B]
  [Algebra B A]
  {q : PrimeSpectrum B} :
  fiberKrullDim (A := A) q ≤ fiberKrullDim (A := A) (genericPoint B) :=
  fiberKrullDim_le_generic_aux

public abbrev ChevalleyFiberDim.Lemma33Data.fiber_nontrivial
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  {L : Lemma33Data B A}
  {q : PrimeSpectrum B}
  (hq : q ∈ (↑(basicOpen L.b) : Set (PrimeSpectrum B))) :
  Nontrivial (A ⧸ (q.asIdeal.map (algebraMap B A))) :=
  lemma33Data_fiber_nontrivial_aux hq

public abbrev ChevalleyFiberDim.Lemma33Data.fiberKrullDim_nonneg
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  {L : Lemma33Data B A}
  {q : PrimeSpectrum B}
  (hq : q ∈ (↑(basicOpen L.b) : Set (PrimeSpectrum B))) :
  (0 : WithBot ℕ∞) ≤ fiberKrullDim (A := A) q :=
  lemma33Data_fiberKrullDim_nonneg_aux hq

public abbrev ChevalleyFiberDim.fiberDimGeInImage_eq_inter
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  {d : ℕ} :
  fiberDimGeInImage (A := A) d = Set.range (PrimeSpectrum.comap (algebraMap B A)) ∩ fiberDimGe (A := A) (d : WithBot ℕ∞) :=
  fiberDimGeInImage_eq_inter_aux

public abbrev ChevalleyFiberDim.flat_morphism_isOpenMap
  {B A : Type*}
  [CommRing B]
  [CommRing A]
  [IsNoetherianRing B]
  [Algebra B A]
  [Algebra.FiniteType B A]
  [Module.Flat B A] :
  IsOpenMap (PrimeSpectrum.comap (algebraMap B A)) :=
  flat_morphism_isOpenMap_aux

public abbrev ChevalleyFiberDim.chevalley_thm21_2_part1
  {B A : Type*}
  [CommRing B]
  [CommRing A]
  [IsNoetherianRing B]
  [Algebra B A]
  [Algebra.FiniteType B A] :
  IsConstructible (Set.range (PrimeSpectrum.comap (algebraMap B A))) :=
  chevalley_thm21_2_part1_aux


-- created on 2026-10-23
-- updated on 2026-12-17
