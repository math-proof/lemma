module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.AlgebraicGeometryI.code.RegularLocalRing
open KaehlerDifferential Algebra IsLocalRing
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isRegularLocal_iff_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
@[path]
private lemma main
  {R : Type u}
  [CommRing R]
  [IsLocalRing R]
  [IsNoetherianRing R] :
-- imply
  IsRegularLocal R ↔ ringKrullDim R = ↑(embDim R) :=
-- proof
  Iff.rfl


/--
[isRegularLocal_iff_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
public abbrev isRegularLocal_iff_eq := @_root_.main

/--
[isRegularLocal_iff_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
@[path]
private lemma isRegularLocal_iff_le_path
  {R : Type u}
  [CommRing R]
  [IsLocalRing R]
  [IsNoetherianRing R] :
-- imply
  IsRegularLocal R ↔ (↑(embDim R) ≤ ringKrullDim R) := by
-- proof
  constructor
  · intro h
    exact le_of_eq h.symm
  · intro h
    exact le_antisymm (krullDim_le_embDim R) h


/--
[isRegularLocal_iff_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
public abbrev isRegularLocal_iff_le := @_root_.isRegularLocal_iff_le_path

/--
[prop30_inequality](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
@[path]
private lemma prop30_inequality_path
  {R : Type u}
  [CommRing R]
  [IsLocalRing R]
  [IsNoetherianRing R] :
-- imply
  ringKrullDim R ≤ ↑(embDim R) :=
-- proof
  krullDim_le_embDim R


/--
[prop30_inequality](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
public abbrev prop30_inequality := @_root_.prop30_inequality_path

/--
[isRegularLocal_iff_embDim_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
@[path]
private lemma isRegularLocal_iff_embDim_eq_path
  {R : Type u}
  [CommRing R]
  [IsLocalRing R]
  [IsNoetherianRing R] :
-- imply
  IsRegularLocal R ↔ ↑(embDim R) = ringKrullDim R := by
-- proof
  rw [main]
  exact ⟨Eq.symm, Eq.symm⟩
section CotangentSpaceConnection
variable (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]


/--
[isRegularLocal_iff_embDim_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
public abbrev isRegularLocal_iff_embDim_eq := @_root_.isRegularLocal_iff_embDim_eq_path

/--
[cotangentSpace_finiteDimensional_regular](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
@[path]
private lemma cotangentSpace_finiteDimensional_regular_path
  {R : Type u}
  [CommRing R]
  [IsLocalRing R]
  [IsNoetherianRing R] :
-- imply
  FiniteDimensional (ResidueField R) (CotangentSpace R) :=
-- proof
  inferInstance


/--
[cotangentSpace_finiteDimensional_regular](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
public abbrev cotangentSpace_finiteDimensional_regular := @_root_.cotangentSpace_finiteDimensional_regular_path

/--
[cotangentSpace_subsingleton_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
@[path]
private lemma cotangentSpace_subsingleton_iff_path
  {R : Type u}
  [CommRing R]
  [IsLocalRing R]
  [IsNoetherianRing R] :
-- imply
  Subsingleton (CotangentSpace R) ↔ IsField R :=
-- proof
  subsingleton_cotangentSpace_iff


/--
[cotangentSpace_subsingleton_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
public abbrev cotangentSpace_subsingleton_iff := @_root_.cotangentSpace_subsingleton_iff_path

/--
[cotangentSpace_finrank_le_one_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
@[path]
private lemma cotangentSpace_finrank_le_one_iff_path
  {R : Type u}
  [CommRing R]
  [IsLocalRing R]
  [IsNoetherianRing R] :
-- imply
  Module.finrank (ResidueField R) (CotangentSpace R) ≤ 1 ↔ (maximalIdeal R).IsPrincipal :=
-- proof
  finrank_cotangentSpace_le_one_iff
end CotangentSpaceConnection
section SmoothnessRegularity
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]


/--
[cotangentSpace_finrank_le_one_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
public abbrev cotangentSpace_finrank_le_one_iff := @_root_.cotangentSpace_finrank_le_one_iff_path

/--
[smooth_at_implies_exists_smooth_localization](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
@[path]
private lemma smooth_at_implies_exists_smooth_localization_path
  {R : Type u}
  {A : Type v}
  [CommRing R]
  [CommRing A]
  [Algebra R A]
  [FinitePresentation R A]
  {p : Ideal A}
  [p.IsPrime]
  [IsSmoothAt R p] :
-- imply
  ∃ f ∉ p, Smooth R (Localization.Away f) :=
-- proof
  exists_localization_smooth_of_smooth_at p


/--
[smooth_at_implies_exists_smooth_localization](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
public abbrev smooth_at_implies_exists_smooth_localization := @_root_.smooth_at_implies_exists_smooth_localization_path

/--
[smooth_locus_regularity_criterion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
@[path]
private lemma smooth_locus_regularity_criterion_path
  {R : Type u}
  {A : Type v}
  [CommRing R]
  [CommRing A]
  [Algebra R A]
  [EssFiniteType R A] :
-- imply
  smoothLocus R A = (Module.support A (H1Cotangent R A))ᶜ ∩ Module.freeLocus A Ω[A⁄R] :=
-- proof
  smoothLocus_eq_kahler_free_locus


/--
[smooth_locus_regularity_criterion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
public abbrev smooth_locus_regularity_criterion := @_root_.smooth_locus_regularity_criterion_path

/--
[smooth_iff_all_local_rings_in_smooth_locus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
@[path]
private lemma smooth_iff_all_local_rings_in_smooth_locus_path
  {R : Type u}
  {A : Type v}
  [CommRing R]
  [CommRing A]
  [Algebra R A]
  [FinitePresentation R A] :
-- imply
  smoothLocus R A = Set.univ ↔ FormallySmooth R A :=
-- proof
  smooth_iff_smoothLocus_univ
end SmoothnessRegularity
section Examples
variable (k : Type u) [Field k]


/--
[smooth_iff_all_local_rings_in_smooth_locus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
public abbrev smooth_iff_all_local_rings_in_smooth_locus := @_root_.smooth_iff_all_local_rings_in_smooth_locus_path

/--
[field_isRegular](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
@[path]
private lemma field_isRegular_path
  {k : Type u}
  [Field k]
-- given
  (hk : IsField k) :
-- imply
  IsRegularLocal k :=
-- proof
  isRegularLocal_of_field k hk


/--
[field_isRegular](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
public abbrev field_isRegular := @_root_.field_isRegular_path

/--
[DVR_isRegular](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
@[path]
private lemma DVR_isRegular_path
  {k : Type u}
  [Field k]
  {R : Type u}
  [CommRing R]
  [IsDomain R]
  [IsDiscreteValuationRing R] :
-- imply
  IsRegularLocal R :=
-- proof
  isRegularLocal_of_DVR R


/--
[DVR_isRegular](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
public abbrev DVR_isRegular := @_root_.DVR_isRegular_path

/--
[polynomial_ring_dim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
@[path]
private lemma polynomial_ring_dim_path
  {k : Type u}
  [Field k]
  {n : ℕ} :
-- imply
  ringKrullDim (MvPolynomial (Fin n) k) = ↑n :=
-- proof
  smooth_ringKrullDim_mvPolynomial k n


/--
[polynomial_ring_dim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
public abbrev polynomial_ring_dim := @_root_.polynomial_ring_dim_path

/--
[prop30_for_polynomial_localization](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RegularLocalRing.lean)
-/
@[path]
private lemma prop30_for_polynomial_localization_path
  {k : Type u}
  [Field k]
  {n : ℕ}
  {𝔭 : Ideal (MvPolynomial (Fin n) k)}
  [𝔭.IsPrime] :
-- imply
  ringKrullDim (Localization.AtPrime 𝔭) ≤ ↑(embDim (Localization.AtPrime 𝔭)) :=
-- proof
  localization_mvPoly_krullDim_le_embDim k n 𝔭
end Examples


-- created on 2026-10-23
-- updated on 2026-12-30