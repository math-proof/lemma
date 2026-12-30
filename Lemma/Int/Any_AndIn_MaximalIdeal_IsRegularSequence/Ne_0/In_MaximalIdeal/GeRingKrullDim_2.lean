import Mathlib
import Initialize.Tactic.Attr.Basic
open scoped Pointwise


/--
[IsIntegrallyClosed_exists_isRegular_pair_of_two_le_ringKrullDim](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_IsIntegrallyClosed_exists_isRegular_pair_of_two_le_ringKrullDim.lean)
-/
@[path]
private lemma main
  [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsLocalRing B] [IsIntegrallyClosed B]
  {t : B}
-- given
  (h₀ : ringKrullDim B ≥ 2)
  (h₁ : t ∈ IsLocalRing.maximalIdeal B)
  (h₂ : t ≠ 0) :
-- imply
  ∃ b : B, b ∈ IsLocalRing.maximalIdeal B ∧ RingTheory.Sequence.IsRegular B [t, b] := by
-- proof
  classical
    set 𝔪 : Ideal B := IsLocalRing.maximalIdeal B with h𝔪
    have h𝔪max : 𝔪.IsMaximal := IsLocalRing.maximalIdeal.isMaximal B
    have key : ∃ b ∈ 𝔪, IsSMulRegular (QuotSMulTop t B) b := by
      by_contra hcon
      push Not at hcon
      have hsub : (𝔪 : Set B) ⊆ ⋃ p ∈ associatedPrimes B (QuotSMulTop t B), (p : Set B) := by
        rw [biUnion_associatedPrimes_eq_compl_regular]
        exact fun b hb => hcon b hb
      have hfin := associatedPrimes.finite B (QuotSMulTop t B)
      have hsub' : (𝔪 : Set B) ⊆ ⋃ p ∈ (↑hfin.toFinset : Set (Ideal B)), (p : Set B) := by
        simpa only [Set.Finite.coe_toFinset] using hsub
      obtain ⟨p, hp, h𝔪p⟩ := (Ideal.subset_union_prime (f := fun q : Ideal B => q) 𝔪 𝔪
        (fun q hq _ _ => ((hfin.mem_toFinset).mp hq).isPrime)).mp hsub'
      have hpA : IsAssociatedPrime p (QuotSMulTop t B) := (hfin.mem_toFinset).mp hp
      have hp𝔪 : p = 𝔪 := (h𝔪max.eq_of_le hpA.isPrime.ne_top h𝔪p).symm
      obtain ⟨-, x, hx⟩ := isAssociatedPrime_iff.mp hpA
      rw [hp𝔪] at hx
      have hann : ∀ m ∈ 𝔪, m • x = 0 := fun m hm => by
        have h : m ∈ (⊥ : Submodule B (QuotSMulTop t B)).colon {x} := hx ▸ hm
        refine (Submodule.mem_bot B).mp (Submodule.mem_colon_singleton.mp h)
      have hx0 : x ≠ 0 := by
        intro h0
        apply h𝔪max.ne_top
        rw [Ideal.eq_top_iff_one, hx]
        exact Submodule.mem_colon_singleton.mpr (by rw [h0, smul_zero]; exact Submodule.zero_mem _)
      obtain ⟨b₀, rfl⟩ := Submodule.Quotient.mk_surjective (t • (⊤ : Submodule B B)) x
      have hb₀ : b₀ ∉ t • (⊤ : Submodule B B) := fun h => hx0 ((Submodule.Quotient.mk_eq_zero _).mpr h)
      have hdiv : ∀ m ∈ 𝔪, ∃ c : B, t * c = m * b₀ := fun m hm => by
        have h1 : (Submodule.Quotient.mk (m * b₀) : QuotSMulTop t B) = 0 := by
          have h := hann m hm
          rwa [← Submodule.Quotient.mk_smul, smul_eq_mul] at h
        rw [Submodule.Quotient.mk_eq_zero] at h1
        obtain ⟨c, -, hc⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h1
        exact ⟨c, by simpa [smul_eq_mul] using hc⟩
      choose! e he using hdiv
      if hcase : ∀ m ∈ 𝔪, e m ∈ 𝔪 then
        let K := FractionRing B
        have hinj : Function.Injective (algebraMap B K) := IsFractionRing.injective B K
        have htK : algebraMap B K t ≠ 0 := (map_ne_zero_iff _ hinj).mpr h₂
        set c : K := algebraMap B K b₀ / algebraMap B K t with hc
        have hcm : ∀ m ∈ 𝔪, c * algebraMap B K m = algebraMap B K (e m) := fun m hm => by
          rw [hc, div_mul_eq_mul_div, div_eq_iff htK, ← map_mul, ← map_mul, mul_comm (e m) t, he m hm, mul_comm b₀ m]
        let N : Submodule B K := Submodule.map (Algebra.linearMap B K) 𝔪
        have hN0 : N ≠ ⊥ := by
          intro h
          have h' : algebraMap B K t ∈ N := Submodule.mem_map_of_mem (f := Algebra.linearMap B K) h₁
          rw [h, Submodule.mem_bot] at h'
          exact htK h'
        have hNfg : N.FG := (IsNoetherian.noetherian 𝔪).map (Algebra.linearMap B K)
        have hcN : ∀ n ∈ N, c • n ∈ N := by
          rintro n ⟨m, hm, rfl⟩
          refine ⟨e m, hcase m hm, ?_⟩
          simp only [Algebra.linearMap_apply, smul_eq_mul]
          exact (hcm m hm).symm
        have hcint : IsIntegral B c := isIntegral_of_smul_mem_submodule N hN0 hNfg c hcN
        obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hcint
        apply hb₀
        refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, Submodule.mem_top, ?_⟩
        apply hinj
        rw [smul_eq_mul, map_mul, hy, hc, ← mul_div_assoc, mul_div_cancel_left₀ _ htK]
      else
        push Not at hcase
        obtain ⟨m, hm, hem⟩ := hcase
        have hu : IsUnit (e m) := by
          by_contra h
          exact hem ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr h))
        obtain ⟨u, hu'⟩ := hu
        have h𝔪eq : 𝔪 = Ideal.span {m} := by
          refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hm)
          intro m' hm'
          have h1 : t * (m' * e m) = t * (m * e m') := calc
            _ = m' * (t * e m) := by ring
            _ = m' * (m * b₀) := by rw [he m hm]
            _ = m * (m' * b₀) := by ring
            _ = m * (t * e m') := by rw [he m' hm']
            _ = t * (m * e m') := by ring
          have h2 : m' * e m = m * e m' := mul_left_cancel₀ h₂ h1
          rw [Ideal.mem_span_singleton']
          refine ⟨e m' * ↑u⁻¹, ?_⟩
          calc
            _ = m * e m' * ↑u⁻¹ := by ring
            _ = m' * e m * ↑u⁻¹ := by rw [h2]
            _ = m' * (↑u * ↑u⁻¹) := by rw [← hu']; ring
            _ = m' := by rw [Units.mul_inv, mul_one]
        have hprinc : (Ideal.span {m} : Ideal B).IsPrincipal := ⟨⟨m, rfl⟩⟩
        have : 𝔪.IsPrime := h𝔪max.isPrime
        have hmin : IsLocalRing.maximalIdeal B ∈ (Ideal.span {m} : Ideal B).minimalPrimes := by
          rw [← h𝔪eq, Ideal.minimalPrimes_eq_subsingleton_self]
          exact Set.mem_singleton _
        have hh : (IsLocalRing.maximalIdeal B).height ≤ 1 :=
          Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes_of_isLocalRing (Ideal.span {m}) hmin
        have h2 : (2 : WithBot ENat) ≤ ((IsLocalRing.maximalIdeal B).height : WithBot ENat) := by
          rwa [IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
        have h2' : (2 : ENat) ≤ (IsLocalRing.maximalIdeal B).height := by
          rwa [← WithBot.coe_le_coe, WithBot.coe_ofNat]
        have h21 : (2 : ENat) ≤ 1 := h2'.trans hh
        refine absurd h21 (by decide)
    obtain ⟨b, hb, hreg⟩ := key
    refine ⟨b, hb, ?_⟩
    have hannB : Module.annihilator B B ≠ ⊤ := by
      intro h
      have h1 : (1 : B) ∈ Module.annihilator B B := h ▸ Submodule.mem_top
      rw [Module.mem_annihilator] at h1
      exact one_ne_zero ((one_smul B (1 : B)).symm.trans (h1 1))
    have hjac : ∀ r ∈ [t, b], r ∈ (Module.annihilator B B).jacobson := by
      intro r hr
      rw [IsLocalRing.jacobson_eq_maximalIdeal _ hannB]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      obtain rfl | rfl := hr
      · exact h₁
      · exact hb
    have htreg : IsSMulRegular B t := fun x y h => mul_left_cancel₀ h₂ h
    rw [RingTheory.Sequence.isRegular_iff_isWeaklyRegular_of_subset_jacobson_annihilator hjac,
      RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨htreg, hreg⟩


-- created on 2026-10-23
-- updated on 2026-12-30
