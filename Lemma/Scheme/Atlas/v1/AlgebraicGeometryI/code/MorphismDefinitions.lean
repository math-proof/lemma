module
public import Initialize.Tactic.Attr.Basic
public import Abbrev.v1.Atlas.AlgebraicGeometryI.code.MorphismDefinitions
open PrimeSpectrum MorphismDefinitions


/--
[isFiniteAlgebra_isIntegral](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/MorphismDefinitions.lean)
-/
@[path]
private lemma isFiniteAlgebra_isIntegral_aux
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  [Module.Finite B A] :
-- imply
  Algebra.IsIntegral B A :=
-- proof
  Algebra.IsIntegral.of_finite B A

/--
[finite_morphism_isClosedMap](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/MorphismDefinitions.lean)
-/
@[path]
private lemma finite_morphism_isClosedMap_aux
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  [Module.Finite B A] :
-- imply
  IsClosedMap (PrimeSpectrum.comap (algebraMap B A)) := by
-- proof
  apply PrimeSpectrum.isClosedMap_comap_of_isIntegral
  intro x
  exact (Algebra.IsIntegral.of_finite B A).isIntegral x

/--
[finite_morphism_finite_fibers](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/MorphismDefinitions.lean)
-/
@[path]
private lemma finite_morphism_finite_fibers_aux
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  [Module.Finite B A]
  {𝔭 : PrimeSpectrum B} :
-- imply
  Set.Finite (PrimeSpectrum.comap (algebraMap B A) ⁻¹' {𝔭}) :=
-- proof
  Algebra.QuasiFinite.finite_comap_preimage_singleton 𝔭

/--
[finite_morphism_surjective_on_spec](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/MorphismDefinitions.lean)
-/
@[path]
private lemma finite_morphism_surjective_on_spec_aux
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  [Module.Finite B A]
-- given
  (hinj : Function.Injective (algebraMap B A)) :
-- imply
  Function.Surjective (PrimeSpectrum.comap (algebraMap B A)) := by
-- proof
  apply RingHom.IsIntegral.comap_surjective _ hinj
  intro x
  exact (Algebra.IsIntegral.of_finite B A).isIntegral x

/--
[finite_morphism_fiber_finite_nonempty](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/MorphismDefinitions.lean)
-/
@[path]
private lemma main
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  [Module.Finite B A]
  {𝔭 : PrimeSpectrum B}
-- given
  (hinj : Function.Injective (algebraMap B A)) :
-- imply
  (PrimeSpectrum.comap (algebraMap B A) ⁻¹' {𝔭}).Finite ∧
    (PrimeSpectrum.comap (algebraMap B A) ⁻¹' {𝔭}).Nonempty := by
-- proof
  refine ⟨finite_morphism_finite_fibers_aux, ?_⟩
  obtain ⟨q, hq⟩ := finite_morphism_surjective_on_spec_aux hinj 𝔭
  exact ⟨q, hq ▸ Set.mem_preimage.mpr rfl⟩

/--
[finite_morphism_dim_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/MorphismDefinitions.lean)
-/
@[path]
private lemma finite_morphism_dim_eq_aux
  [CommRing B]
  [CommRing A]
  [Algebra B A]
  [Module.Finite B A]
-- given
  (hinj : Function.Injective (algebraMap B A)) :
-- imply
  ringKrullDim A = ringKrullDim B :=
-- proof
  FiniteMorphismDimension.ringKrullDim_eq_of_injective_finite hinj


-- created on 2026-10-23
-- updated on 2026-12-06
