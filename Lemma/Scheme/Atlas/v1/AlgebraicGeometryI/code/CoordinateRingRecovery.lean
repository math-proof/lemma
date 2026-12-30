module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.CoordinateRingRecovery
open AlgebraicGeometry PrimeSpectrum
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[specQuasiCompact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CoordinateRingRecovery.lean)
-/
@[path]
private lemma main
  {R : Type*}
  [CommRing R] :
-- imply
  CompactSpace (PrimeSpectrum R) :=
-- proof
  PrimeSpectrum.compactSpace
section ClosedSubspace


/--
[specQuasiCompact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CoordinateRingRecovery.lean)
-/
public abbrev specQuasiCompact := @_root_.main

/--
[closedSubspace_isClosedEmbedding](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CoordinateRingRecovery.lean)
-/
@[path]
private lemma closedSubspace_isClosedEmbedding_path
  {A : Type*}
  [CommRing A]
  {I : Ideal A} :
-- imply
  Topology.IsClosedEmbedding (PrimeSpectrum.comap (Ideal.Quotient.mk I)) :=
-- proof
  PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _
    Ideal.Quotient.mk_surjective


/--
[closedSubspace_isClosedEmbedding](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CoordinateRingRecovery.lean)
-/
public abbrev closedSubspace_isClosedEmbedding := @_root_.closedSubspace_isClosedEmbedding_path

/--
[closedSubspace_range_eq_zeroLocus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CoordinateRingRecovery.lean)
-/
@[path]
private lemma closedSubspace_range_eq_zeroLocus_path
  {A : Type*}
  [CommRing A]
  {I : Ideal A} :
-- imply
  Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) = PrimeSpectrum.zeroLocus (I : Set A) := by
-- proof
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective]
  congr 1
  ext x
  simp
end ClosedSubspace
section HilbertBasis


/--
[closedSubspace_range_eq_zeroLocus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CoordinateRingRecovery.lean)
-/
public abbrev closedSubspace_range_eq_zeroLocus := @_root_.closedSubspace_range_eq_zeroLocus_path

/--
[hilbertBasisTheorem_mv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CoordinateRingRecovery.lean)
-/
@[path]
private lemma hilbertBasisTheorem_mv_path
  {k : Type*}
  [CommRing k]
  [IsNoetherianRing k]
  {n : ℕ} :
-- imply
  IsNoetherianRing (MvPolynomial (Fin n) k) :=
-- proof
  MvPolynomial.isNoetherianRing_fin


/--
[hilbertBasisTheorem_mv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CoordinateRingRecovery.lean)
-/
public abbrev hilbertBasisTheorem_mv := @_root_.hilbertBasisTheorem_mv_path

/--
[hilbertBasisTheorem_field](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CoordinateRingRecovery.lean)
-/
@[path]
private lemma hilbertBasisTheorem_field_path
  {k : Type*}
  [Field k]
  {n : ℕ} :
-- imply
  IsNoetherianRing (MvPolynomial (Fin n) k) :=
-- proof
  MvPolynomial.isNoetherianRing_fin
end HilbertBasis


-- created on 2026-10-23
-- updated on 2026-12-30