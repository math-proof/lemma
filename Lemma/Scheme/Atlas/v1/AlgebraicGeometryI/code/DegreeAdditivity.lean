module
public import Initialize.Tactic.Attr.Basic
public import Structure.v1.Atlas.AlgebraicGeometryI.code.DegreeAdditivity
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option linter.overlappingInstances false
open Submodule DegreeAdditivity


attribute [local instance] K0SESRelation.instN K0SESRelation.modN
  K0SESRelation.instM K0SESRelation.modM K0SESRelation.instP K0SESRelation.modP

/--
[length_eq_torsionDegree_add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean)
-/
@[path]
private lemma main
  [CommRing R]
  [IsDomain R]
  [AddCommGroup M]
  [Module R M] :
-- imply
  Module.length R M = torsionDegree R M + Module.length R (M ⧸ torsion R M) :=
-- proof
  Module.length_eq_add_of_exact
    (torsion R M).subtype (torsion R M).mkQ
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ _)

/--
[torsionDegree_of_torsion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean)
-/
@[path]
private lemma torsionDegree_of_torsion_path
  [CommRing R]
  [IsDomain R]
  [AddCommGroup M]
  [Module R M]
-- given
  (h₀ : Module.IsTorsion R M) :
-- imply
  torsionDegree R M = Module.length R M := by
-- proof
  unfold torsionDegree
  have h : torsion R M = ⊤ := by
    ext x; simp only [mem_top, iff_true]
    exact (mem_torsion_iff x).mpr (@h₀ x)
  rw [h, Module.length_top]

/--
[torsionDegree_of_torsionFree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean)
-/
@[path]
private lemma torsionDegree_of_torsionFree_path
  [CommRing R]
  [IsDomain R]
  [AddCommGroup M]
  [Module R M]
-- given
  (h₀ : Module.IsTorsionFree R M) :
-- imply
  torsionDegree R M = 0 := by
-- proof
  unfold torsionDegree
  rw [isTorsionFree_iff_torsion_eq_bot.mp h₀, Module.length_bot]

/--
[torsionDegree_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean)
-/
@[path]
private lemma torsionDegree_zero_path
  [CommRing R]
  [IsDomain R] :
-- imply
  torsionDegree R PUnit = 0 := by
-- proof
  unfold torsionDegree
  exact Module.length_eq_zero

/--
[LinearMap.map_torsion_mem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean)
-/
@[path]
private lemma map_torsion_mem_path
  [CommRing R]
  [IsDomain R]
  [AddCommGroup N]
  [Module R N]
  [AddCommGroup M]
  [Module R M]
  {f : N →ₗ[R] M}
  {x : N}
-- given
  (h₀ : x ∈ torsion R N) :
-- imply
  f x ∈ torsion R M := by
-- proof
  rw [mem_torsion_iff] at h₀ ⊢
  obtain ⟨⟨a, ha⟩, hax⟩ := h₀
  refine ⟨⟨a, ha⟩, ?_⟩
  show (a : R) • f x = 0
  rw [← f.map_smul]
  have : (a : R) • x = (0 : N) := hax
  rw [this, map_zero]

/--
[lemma34_ses_length_additive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean)
-/
@[path]
private lemma lemma34_ses_length_additive_path
  [Ring R]
  [AddCommGroup N]
  [AddCommGroup M]
  [AddCommGroup P]
  [Module R N]
  [Module R M]
  [Module R P]
  {f : N →ₗ[R] M}
  {g : M →ₗ[R] P}
-- given
  (h₀ : Function.Injective f)
  (h₁ : Function.Surjective g)
  (h₂ : Function.Exact f g) :
-- imply
  Module.length R M = Module.length R N + Module.length R P :=
-- proof
  Module.length_eq_add_of_exact f g h₀ h₁ h₂

/--
[lemma34_submodule](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean)
-/
@[path]
private lemma lemma34_submodule_path
  [Ring R]
  [AddCommGroup M]
  [Module R M]
  {N : Submodule R M} :
-- imply
  Module.length R M = Module.length R N + Module.length R (M ⧸ N) :=
-- proof
  Module.length_eq_add_of_exact N.subtype N.mkQ
    N.subtype_injective N.mkQ_surjective
    (LinearMap.exact_subtype_mkQ N)

/--
[length_le_of_submodule](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean)
-/
@[path]
private lemma length_le_of_submodule_path
  [Ring R]
  [AddCommGroup M]
  [Module R M]
  {N : Submodule R M} :
-- imply
  Module.length R N ≤ Module.length R M :=
-- proof
  Module.length_le_of_injective N.subtype N.subtype_injective

/--
[dvr_ord_uniformizer](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean)
-/
@[path]
private lemma dvr_ord_uniformizer_path
  [CommRing R]
  [IsDomain R]
  [IsDiscreteValuationRing R]
  {π : R}
-- given
  (h₀ : Irreducible π) :
-- imply
  Ring.ord R π = 1 := by
-- proof
  unfold Ring.ord
  rw [Module.length_eq_one_iff, isSimpleModule_iff_quot_maximal]
  exact ⟨Ideal.span {π},
    by rw [← h₀.maximalIdeal_eq]; exact IsLocalRing.maximalIdeal.isMaximal R,
    ⟨LinearEquiv.refl R _⟩⟩

/--
[dvr_ord_uniformizer_pow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean)
-/
@[path]
private lemma dvr_ord_uniformizer_pow_path
  [CommRing R]
  [IsDomain R]
  [IsDiscreteValuationRing R]
  {π : R}
  {n : ℕ}
-- given
  (h₀ : Irreducible π) :
-- imply
  Ring.ord R (π ^ n) = n := by
-- proof
  induction n with
  | zero => simp [Ring.ord]
  | succ k ih =>
    have hπ_nzd : π ∈ nonZeroDivisors R :=
      mem_nonZeroDivisors_iff_ne_zero.mpr h₀.ne_zero
    rw [pow_succ, Ring.ord_mul R hπ_nzd, ih, dvr_ord_uniformizer_path h₀]
    simp [Nat.cast_succ]

/--
[dvr_determinant_length](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean)
-/
@[path]
private lemma dvr_determinant_length_path
  [CommRing R]
  [IsDomain R]
  {a b : R}
-- given
  (h₀ : b ∈ nonZeroDivisors R) :
-- imply
  Ring.ord R (a * b) = Ring.ord R a + Ring.ord R b :=
-- proof
  Ring.ord_mul R h₀

/--
[top_exterior_power_rank_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean)
-/
@[path]
private lemma top_exterior_power_rank_one_path
  [CommRing R]
  [Nontrivial R]
  [StrongRankCondition R]
  {n : ℕ} :
-- imply
  Module.finrank R (⋀[R]^n (Fin n → R)) = 1 := by
-- proof
  rw [exteriorPower.finrank_eq, Module.finrank_pi_fintype]
  simp [Module.finrank_self, Nat.choose_self]

/--
[exterior_power_vanishes_above_rank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean)
-/
@[path]
private lemma exterior_power_vanishes_above_rank_path
  [CommRing R]
  [Nontrivial R]
  [StrongRankCondition R]
  {n p : ℕ}
-- given
  (h₀ : n < p) :
-- imply
  Module.finrank R (⋀[R]^p (Fin n → R)) = 0 := by
-- proof
  rw [exteriorPower.finrank_eq, Module.finrank_pi_fintype]
  simp [Module.finrank_self, Nat.choose_eq_zero_of_lt h₀]

/--
[degree_respects_K0](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean)
-/
@[path]
private lemma degree_respects_K0_path
  [Ring R]
  {r : K0SESRelation R} :
-- imply
  Module.length R r.M = Module.length R r.N + Module.length R r.P :=
-- proof
  Module.length_eq_add_of_exact r.f r.g r.f_inj r.g_surj r.exact

/--
[degree_respects_iso](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean)
-/
@[path]
private lemma degree_respects_iso_path
  [Ring R]
  [AddCommGroup M]
  [Module R M]
  [AddCommGroup N]
  [Module R N]
  {e : M ≃ₗ[R] N} :
-- imply
  Module.length R M = Module.length R N :=
-- proof
  e.length_eq

/--
[degree_additive_prod](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean)
-/
@[path]
private lemma degree_additive_prod_path
  [Ring R]
  [AddCommGroup M]
  [Module R M]
  [AddCommGroup N]
  [Module R N] :
-- imply
  Module.length R (M × N) = Module.length R M + Module.length R N :=
-- proof
  Module.length_prod R M N

/--
[degree_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean)
-/
@[path]
private lemma degree_zero_path
  [Ring R] :
-- imply
  Module.length R PUnit = 0 :=
-- proof
  Module.length_eq_zero

/--
[degree_simple](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean)
-/
@[path]
private lemma degree_simple_path
  [Ring R]
  [AddCommGroup M]
  [Module R M]
  [IsSimpleModule R M] :
-- imply
  Module.length R M = 1 :=
-- proof
  Module.length_eq_one R M

/--
[degree_finite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean)
-/
@[path]
private lemma degree_finite_path
  [Ring R]
  [AddCommGroup M]
  [Module R M]
  [IsArtinian R M]
  [IsNoetherian R M] :
-- imply
  Module.length R M ≠ ⊤ :=
-- proof
  Module.length_ne_top

/--
[dedekind_localization_is_dvr](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean)
-/
@[path]
private lemma dedekind_localization_is_dvr_path
  [CommRing R]
  [IsDomain R]
  [IsDedekindDomain R]
  {P : Ideal R} [P.IsPrime]
-- given
  (h₀ : P ≠ ⊥) :
-- imply
  IsDiscreteValuationRing (Localization.AtPrime P) :=
-- proof
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R h₀ _

/--
[dvr_torsionFree_is_free](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DegreeAdditivity.lean)
-/
@[path]
private lemma dvr_torsionFree_is_free_path
  [CommRing R]
  [IsDomain R]
  [IsDiscreteValuationRing R]
  [AddCommGroup M]
  [Module R M]
  [Module.Finite R M]
  [Module.IsTorsionFree R M] :
-- imply
  Module.Free R M :=
-- proof
  inferInstance


public abbrev DegreeAdditivity.length_eq_torsionDegree_add
  [CommRing R]
  [IsDomain R]
  [AddCommGroup M]
  [Module R M] :
-- imply
  Module.length R M = torsionDegree R M + Module.length R (M ⧸ torsion R M) :=
-- proof
  main

public abbrev DegreeAdditivity.torsionDegree_of_torsion
  [CommRing R]
  [IsDomain R]
  [AddCommGroup M]
  [Module R M]
-- given
  (htor : Module.IsTorsion R M) :
-- imply
  torsionDegree R M = Module.length R M :=
-- proof
  torsionDegree_of_torsion_path htor

public abbrev DegreeAdditivity.torsionDegree_of_torsionFree
  [CommRing R]
  [IsDomain R]
  [AddCommGroup M]
  [Module R M]
-- given
  (htf : Module.IsTorsionFree R M) :
-- imply
  torsionDegree R M = 0 :=
-- proof
  torsionDegree_of_torsionFree_path htf

public abbrev DegreeAdditivity.torsionDegree_zero
  {R : Type*}
  [CommRing R]
  [IsDomain R] :
-- imply
  torsionDegree R PUnit = 0 :=
-- proof
  torsionDegree_zero_path

public abbrev DegreeAdditivity.LinearMap.map_torsion_mem
  [CommRing R]
  [IsDomain R]
  [AddCommGroup N]
  [Module R N]
  [AddCommGroup M]
  [Module R M]
  {f : N →ₗ[R] M}
  {x : N}
-- given
  (hx : x ∈ torsion R N) :
-- imply
  f x ∈ torsion R M :=
-- proof
  map_torsion_mem_path hx

public abbrev DegreeAdditivity.lemma34_ses_length_additive
  [Ring R]
  [AddCommGroup N]
  [AddCommGroup M]
  [AddCommGroup P]
  [Module R N]
  [Module R M]
  [Module R P]
  {f : N →ₗ[R] M}
  {g : M →ₗ[R] P}
-- given
  (hf : Function.Injective f)
  (hg : Function.Surjective g)
  (hex : Function.Exact f g) :
-- imply
  Module.length R M = Module.length R N + Module.length R P :=
-- proof
  lemma34_ses_length_additive_path hf hg hex

public abbrev DegreeAdditivity.lemma34_submodule
  [Ring R]
  [AddCommGroup M]
  [Module R M]
  {N : Submodule R M} :
-- imply
  Module.length R M = Module.length R N + Module.length R (M ⧸ N) :=
-- proof
  lemma34_submodule_path (N := N)

public abbrev DegreeAdditivity.length_le_of_submodule
  [Ring R]
  [AddCommGroup M]
  [Module R M]
  {N : Submodule R M} :
-- imply
  Module.length R N ≤ Module.length R M :=
-- proof
  length_le_of_submodule_path (N := N)

public abbrev DegreeAdditivity.dvr_ord_uniformizer
  {R : Type*}
  [CommRing R]
  [IsDomain R]
  [IsDiscreteValuationRing R]
  {π : R}
-- given
  (hπ : Irreducible π) :
-- imply
  Ring.ord R π = 1 :=
-- proof
  dvr_ord_uniformizer_path hπ

public abbrev DegreeAdditivity.dvr_ord_uniformizer_pow
  {R : Type*}
  [CommRing R]
  [IsDomain R]
  [IsDiscreteValuationRing R]
  {π : R}
  {n : ℕ}
-- given
  (hπ : Irreducible π) :
-- imply
  Ring.ord R (π ^ n) = n :=
-- proof
  dvr_ord_uniformizer_pow_path hπ

public abbrev DegreeAdditivity.dvr_determinant_length
  {R : Type*}
  [CommRing R]
  [IsDomain R]
  {a b : R}
-- given
  (hb : b ∈ nonZeroDivisors R) :
-- imply
  Ring.ord R (a * b) = Ring.ord R a + Ring.ord R b :=
-- proof
  dvr_determinant_length_path hb

public abbrev DegreeAdditivity.top_exterior_power_rank_one
  {R : Type*}
  [CommRing R]
  [Nontrivial R]
  [StrongRankCondition R]
  {n : ℕ} :
-- imply
  Module.finrank R (⋀[R]^n (Fin n → R)) = 1 :=
-- proof
  top_exterior_power_rank_one_path

public abbrev DegreeAdditivity.exterior_power_vanishes_above_rank
  {R : Type*}
  [CommRing R]
  [Nontrivial R]
  [StrongRankCondition R]
  {n p : ℕ}
-- given
  (hp : n < p) :
-- imply
  Module.finrank R (⋀[R]^p (Fin n → R)) = 0 :=
-- proof
  exterior_power_vanishes_above_rank_path hp

public abbrev DegreeAdditivity.degree_respects_K0
  [Ring R]
  {rel : K0SESRelation R} :
-- imply
  Module.length R rel.M = Module.length R rel.N + Module.length R rel.P :=
-- proof
  degree_respects_K0_path (r := rel)

public abbrev DegreeAdditivity.degree_respects_iso
  [Ring R]
  [AddCommGroup M]
  [Module R M]
  [AddCommGroup N]
  [Module R N]
  {e : M ≃ₗ[R] N} :
-- imply
  Module.length R M = Module.length R N :=
-- proof
  degree_respects_iso_path (e := e)

public abbrev DegreeAdditivity.degree_additive_prod
  {R : Type*}
  [Ring R]
  {M N : Type*}
  [AddCommGroup M]
  [Module R M]
  [AddCommGroup N]
  [Module R N] :
-- imply
  Module.length R (M × N) = Module.length R M + Module.length R N :=
-- proof
  degree_additive_prod_path

public abbrev DegreeAdditivity.degree_zero
  {R : Type*}
  [Ring R] :
-- imply
  Module.length R PUnit = 0 :=
-- proof
  degree_zero_path

public abbrev DegreeAdditivity.degree_simple
  {R : Type*}
  [Ring R]
  {M : Type*}
  [AddCommGroup M]
  [Module R M]
  [IsSimpleModule R M] :
-- imply
  Module.length R M = 1 :=
-- proof
  degree_simple_path

public abbrev DegreeAdditivity.degree_finite
  [Ring R]
  [AddCommGroup M]
  [Module R M]
  [IsArtinian R M]
  [IsNoetherian R M] :
-- imply
  Module.length R M ≠ ⊤ :=
-- proof
  degree_finite_path

public abbrev DegreeAdditivity.dedekind_localization_is_dvr
  {R : Type*}
  [CommRing R]
  [IsDomain R]
  [IsDedekindDomain R]
  {P : Ideal R}
  [P.IsPrime]
-- given
  (hP : P ≠ ⊥) :
-- imply
  IsDiscreteValuationRing (Localization.AtPrime P) :=
-- proof
  dedekind_localization_is_dvr_path hP

public abbrev DegreeAdditivity.dvr_torsionFree_is_free
  {R : Type*}
  [CommRing R]
  [IsDomain R]
  [IsDiscreteValuationRing R]
  {M : Type*}
  [AddCommGroup M]
  [Module R M]
  [Module.Finite R M]
  [Module.IsTorsionFree R M] :
-- imply
  Module.Free R M :=
-- proof
  dvr_torsionFree_is_free_path


-- created on 2026-10-23
-- updated on 2026-12-18
