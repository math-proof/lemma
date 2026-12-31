module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.AlgebraicGeometryI.code.CotangentExactSequence
open KaehlerDifferential
open scoped TensorProduct
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[conormalExactSeq_exact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CotangentExactSequence.lean)
-/
@[path]
private lemma main
  {R : Type u}
  [CommRing R]
  [CommRing A]
  [CommRing B]
  [Algebra R A]
  [Algebra A B]
  [Algebra R B]
  [IsScalarTower R A B]
-- given
  (h : Function.Surjective (algebraMap A B)) :
-- imply
  Function.Exact (KaehlerDifferential.kerCotangentToTensor R A B) (KaehlerDifferential.mapBaseChange R A B) :=
-- proof
  KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange R A B h


/--
[conormalExactSeq_exact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CotangentExactSequence.lean)
-/
public abbrev conormalExactSeq_exact := @_root_.main

/--
[conormalExactSeq_mapBaseChange_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CotangentExactSequence.lean)
-/
@[path]
private lemma conormalExactSeq_mapBaseChange_surjective_path
  {R : Type u}
  [CommRing R]
  [CommRing A]
  [CommRing B]
  [Algebra R A]
  [Algebra A B]
  [Algebra R B]
  [IsScalarTower R A B]
-- given
  (h : Function.Surjective (algebraMap A B)) :
-- imply
  Function.Surjective (KaehlerDifferential.mapBaseChange R A B) :=
-- proof
  KaehlerDifferential.mapBaseChange_surjective R A B h


/--
[conormalExactSeq_mapBaseChange_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CotangentExactSequence.lean)
-/
public abbrev conormalExactSeq_mapBaseChange_surjective := @_root_.conormalExactSeq_mapBaseChange_surjective_path

/--
[conormalExactSeq_rightExact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CotangentExactSequence.lean)
-/
@[path]
private lemma conormalExactSeq_rightExact_path
  {R : Type u}
  [CommRing R]
  [CommRing A]
  [CommRing B]
  [Algebra R A]
  [Algebra A B]
  [Algebra R B]
  [IsScalarTower R A B]
-- given
  (h : Function.Surjective (algebraMap A B)) :
-- imply
  Function.Exact (KaehlerDifferential.kerCotangentToTensor R A B) (KaehlerDifferential.mapBaseChange R A B) ∧ Function.Surjective (KaehlerDifferential.mapBaseChange R A B) :=
-- proof
  ⟨KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange R A B h,
    KaehlerDifferential.mapBaseChange_surjective R A B h⟩


/--
[conormalExactSeq_rightExact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CotangentExactSequence.lean)
-/
public abbrev conormalExactSeq_rightExact := @_root_.conormalExactSeq_rightExact_path

/--
[conormalExactSeq_shortExact_of_formallySmooth](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CotangentExactSequence.lean)
-/
@[path]
private lemma conormalExactSeq_shortExact_of_formallySmooth_path
  {R : Type u}
  [CommRing R]
  [CommRing A]
  [CommRing B]
  [Algebra R A]
  [Algebra A B]
  [Algebra R B]
  [IsScalarTower R A B]
  [Algebra.FormallySmooth R A]
  [Algebra.FormallySmooth R B]
-- given
  (h : Function.Surjective (algebraMap A B)) :
-- imply
  Function.Injective (KaehlerDifferential.kerCotangentToTensor R A B) ∧ Function.Exact (KaehlerDifferential.kerCotangentToTensor R A B) (KaehlerDifferential.mapBaseChange R A B) ∧ Function.Surjective (KaehlerDifferential.mapBaseChange R A B) := by
-- proof
  refine ⟨?_, KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange R A B h,
    KaehlerDifferential.mapBaseChange_surjective R A B h⟩
  rw [Algebra.FormallySmooth.kerCotangentToTensor_injective_iff h]
  infer_instance


/--
[conormalExactSeq_shortExact_of_formallySmooth](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CotangentExactSequence.lean)
-/
public abbrev conormalExactSeq_shortExact_of_formallySmooth := @_root_.conormalExactSeq_shortExact_of_formallySmooth_path

/--
[conormalExactSeq_splitInjection](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CotangentExactSequence.lean)
-/
@[path]
private lemma conormalExactSeq_splitInjection_path
  {R : Type u}
  [CommRing R]
  [CommRing A]
  [CommRing B]
  [Algebra R A]
  [Algebra A B]
  [Algebra R B]
  [IsScalarTower R A B]
  [Algebra.FormallySmooth R A]
  [Algebra.FormallySmooth R B]
-- given
  (h : Function.Surjective (algebraMap A B)) :
-- imply
  ∃ l : (B ⊗[A] Ω[A⁄R]) →ₗ[A] (RingHom.ker (algebraMap A B)).Cotangent, l ∘ₗ (KaehlerDifferential.kerCotangentToTensor R A B) = LinearMap.id :=
-- proof
  (Algebra.FormallySmooth.iff_split_injection h).mp inferInstance
section Corollary26
variable (R : Type u) [CommRing R]
variable {A B : Type*} [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]


/--
[conormalExactSeq_splitInjection](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CotangentExactSequence.lean)
-/
public abbrev conormalExactSeq_splitInjection := @_root_.conormalExactSeq_splitInjection_path

/--
[conormalSequence_shortExact_of_smooth](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CotangentExactSequence.lean)
-/
@[path]
private lemma conormalSequence_shortExact_of_smooth_path
  {R : Type u}
  [CommRing R]
  [CommRing A]
  [CommRing B]
  [Algebra R A]
  [Algebra A B]
  [Algebra R B]
  [IsScalarTower R A B]
  [Algebra.FormallySmooth R A]
  [Algebra.FormallySmooth R B]
-- given
  (h : Function.Surjective (algebraMap A B)) :
-- imply
  Function.Injective (KaehlerDifferential.kerCotangentToTensor R A B) ∧ Function.Exact (KaehlerDifferential.kerCotangentToTensor R A B) (KaehlerDifferential.mapBaseChange R A B) ∧ Function.Surjective (KaehlerDifferential.mapBaseChange R A B) := by
-- proof
  refine ⟨?_, KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange R A B h,
    KaehlerDifferential.mapBaseChange_surjective R A B h⟩
  rw [Algebra.FormallySmooth.kerCotangentToTensor_injective_iff h]
  infer_instance
end Corollary26


-- created on 2026-10-23
-- updated on 2026-12-30