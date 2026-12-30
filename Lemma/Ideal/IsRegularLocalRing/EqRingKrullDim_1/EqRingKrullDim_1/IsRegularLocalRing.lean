import Mathlib
import Initialize.Tactic.Attr.Basic
open IsLocalRing


private lemma map_mk_maximalIdeal
  {R : Type u} [CommRing R] [IsLocalRing R]
  {I : Ideal R}
-- given
  (h₀ : I ≠ ⊤) :
-- imply
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr h₀
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  (maximalIdeal R).map (Ideal.Quotient.mk I) = maximalIdeal (R ⧸ I) := by
-- proof
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr h₀
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  ext x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp [sup_eq_left.mpr (le_maximalIdeal h₀)]


/--
[Algebra_FormallyUnramified_isRegularLocalRing_quotient_span_of_ringKrullDim_quotient_eq_one](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_Algebra_FormallyUnramified_isRegularLocalRing_quotient_span_of_ringKrullDim_quotient_eq_one.lean)
-/
@[path]
private lemma main
  {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
  {ϖ : R}
-- given
  (h₁ : IsRegularLocalRing (R ⧸ Ideal.span {ϖ}))
  (h₂ : ringKrullDim (R ⧸ Ideal.span {ϖ}) = 1)
  (h₃ : ringKrullDim (S ⧸ Ideal.span {algebraMap R S ϖ}) = 1) :
-- imply
  IsRegularLocalRing (S ⧸ Ideal.span {algebraMap R S ϖ}) := by
-- proof
  classical
  have hIR : Ideal.span {ϖ} ≠ ⊤ := by
    intro h
    have : Subsingleton (R ⧸ Ideal.span {ϖ}) := Ideal.Quotient.subsingleton_iff.mpr h
    rw [ringKrullDim_eq_bot_of_subsingleton] at h₂
    apply absurd h₂ (by decide)
  have hIS : Ideal.span {algebraMap R S ϖ} ≠ ⊤ := by
    intro h
    have : Subsingleton (S ⧸ Ideal.span {algebraMap R S ϖ}) := Ideal.Quotient.subsingleton_iff.mpr h
    rw [ringKrullDim_eq_bot_of_subsingleton] at h₃
    apply absurd h₃ (by decide)
  have : Nontrivial (R ⧸ Ideal.span {ϖ}) := Ideal.Quotient.nontrivial_iff.mpr hIR
  have : Nontrivial (S ⧸ Ideal.span {algebraMap R S ϖ}) := Ideal.Quotient.nontrivial_iff.mpr hIS
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {algebraMap R S ϖ})) Ideal.Quotient.mk_surjective
  have := h₁
  have hsr : (maximalIdeal (R ⧸ Ideal.span {ϖ})).spanFinrank = 1 := by
    have h := h₁.spanFinrank_maximalIdeal
    rw [h₂] at h
    exact_mod_cast h
  obtain ⟨s, hscard, hsspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal (R ⧸ Ideal.span {ϖ})))
  rw [hsr, Finset.card_eq_one] at hscard
  obtain ⟨tbar, rfl⟩ := hscard
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective tbar
  rw [Finset.coe_singleton] at hsspan
  have hmR : maximalIdeal R = Ideal.span {ϖ, t} := by
    have hmap := map_mk_maximalIdeal (I := Ideal.span {ϖ}) hIR
    have hcomap := congrArg (Ideal.comap (Ideal.Quotient.mk (Ideal.span {ϖ}))) hmap
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.mpr (le_maximalIdeal hIR)] at hcomap
    rw [hcomap, ← hsspan]
    have hspan : (Submodule.span (R ⧸ Ideal.span {ϖ}) {Ideal.Quotient.mk (Ideal.span {ϖ}) t} : Ideal (R ⧸ Ideal.span {ϖ})) =
        (Ideal.span {t}).map (Ideal.Quotient.mk (Ideal.span {ϖ})) := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [hspan, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      Set.insert_eq, Ideal.span_union, sup_comm]
  have hmS : maximalIdeal S = Ideal.span {algebraMap R S ϖ, algebraMap R S t} := by
    rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S), hmR, Ideal.map_span, Set.image_pair]
  have hmQ : maximalIdeal (S ⧸ Ideal.span {algebraMap R S ϖ}) =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {algebraMap R S ϖ}) (algebraMap R S t)} := by
    have h0 : Ideal.Quotient.mk (Ideal.span {algebraMap R S ϖ}) (algebraMap R S ϖ) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [← map_mk_maximalIdeal (I := Ideal.span {algebraMap R S ϖ}) hIS, hmS, Ideal.map_span, Set.image_pair, h0,
      Ideal.span_insert_zero]
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
  rw [h₃, hmQ]
  have := Submodule.spanFinrank_span_le_ncard_of_finite (R := S ⧸ Ideal.span {algebraMap R S ϖ})
    (M := S ⧸ Ideal.span {algebraMap R S ϖ}) (Set.finite_singleton (Ideal.Quotient.mk (Ideal.span {algebraMap R S ϖ}) (algebraMap R S t)))
  rw [Set.ncard_singleton] at this
  exact_mod_cast this


-- created on 2026-10-13
-- updated on 2026-12-30
