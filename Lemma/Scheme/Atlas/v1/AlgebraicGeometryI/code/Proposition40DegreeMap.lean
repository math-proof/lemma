module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.Proposition40DegreeMap.Part3
open CategoryTheory Proposition40


/--
[K0Coh.ses_relation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Proposition40DegreeMap.lean)
-/
@[path]
private lemma ses_relation_aux
  {D : SmoothCompleteCurveCohData.{u,v}}
  {S : ShortComplex D.CohSheaf} [Mono S.f] [Epi S.g]
-- given
  (hex : S.Exact) :
-- imply
  K0Coh.classOf D S.X₂ = K0Coh.classOf D S.X₁ + K0Coh.classOf D S.X₃ := by
-- proof
  unfold K0Coh.classOf
  rw [← QuotientAddGroup.mk_add]
  apply QuotientAddGroup.eq.mpr
  have hmem : FreeAbelianGroup.of S.X₂ - FreeAbelianGroup.of S.X₁ -
    FreeAbelianGroup.of S.X₃ ∈ CohSESRelSubgroup D :=
    AddSubgroup.subset_closure ⟨S, inferInstance, inferInstance, hex, rfl⟩
  have : -FreeAbelianGroup.of S.X₂ + (FreeAbelianGroup.of S.X₁ + FreeAbelianGroup.of S.X₃) =
    -(FreeAbelianGroup.of S.X₂ - FreeAbelianGroup.of S.X₁ - FreeAbelianGroup.of S.X₃) := by
    simp [sub_eq_add_neg]; abel
  rw [this]
  exact (CohSESRelSubgroup D).neg_mem hmem

/--
[proposition_40_delta_on_class](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Proposition40DegreeMap.lean)
-/
@[path]
private lemma delta_on_class_aux
  {D : SmoothCompleteCurveCohData.{u,v}}
  {ℱ : D.CohSheaf} :
-- imply
  degreeMapK0 D (K0Coh.classOf D ℱ) = D.degree ℱ := by
-- proof
  unfold degreeMapK0 K0Coh.classOf
  simp only [QuotientAddGroup.lift_mk, FreeAbelianGroup.lift_apply_of]

/--
[proposition_40_delta_well_defined](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Proposition40DegreeMap.lean)
-/
@[path]
private lemma delta_well_defined_aux
  {D : SmoothCompleteCurveCohData.{u,v}} :
-- imply
  ∃ δ : K0Coh D →+ ℤ, ∀ ℱ : D.CohSheaf, δ (K0Coh.classOf D ℱ) = D.degree ℱ :=
-- proof
  ⟨degreeMapK0 D, fun _ => delta_on_class_aux⟩

/--
[degreeMapK0_ses](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Proposition40DegreeMap.lean)
-/
@[path]
private lemma main
  {D : SmoothCompleteCurveCohData.{u,v}}
  {S : ShortComplex D.CohSheaf} [Mono S.f] [Epi S.g]
-- given
  (hex : S.Exact) :
-- imply
  degreeMapK0 D (K0Coh.classOf D S.X₂) = degreeMapK0 D (K0Coh.classOf D S.X₁) + degreeMapK0 D (K0Coh.classOf D S.X₃) := by
-- proof
  rw [delta_on_class_aux, delta_on_class_aux, delta_on_class_aux]
  exact degree_additive D S hex

/--
[degree_additive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Proposition40DegreeMap.lean)
-/
@[path]
private lemma degree_additive_aux
  {D : SmoothCompleteCurveCohData.{u,v}}
  {S : ShortComplex D.CohSheaf} [Mono S.f] [Epi S.g]
-- given
  (hex : S.Exact) :
-- imply
  D.degree S.X₂ = D.degree S.X₁ + D.degree S.X₃ := by
-- proof
  apply Proposition40.degree_additive D S hex

/--
[degree_lift_ker_contains_relations](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Proposition40DegreeMap.lean)
-/
@[path]
private lemma degree_lift_ker_contains_relations_aux
  {D : SmoothCompleteCurveCohData.{u,v}} :
-- imply
  CohSESRelSubgroup D ≤ (FreeAbelianGroup.lift D.degree).ker := by
-- proof
  apply Proposition40.degree_lift_ker_contains_relations D


-- created on 2026-10-23
-- updated on 2026-12-06
