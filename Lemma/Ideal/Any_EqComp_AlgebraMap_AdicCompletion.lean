import Initialize.Tactic.Attr.Basic
import Mathlib
open AdicCompletion


lemma exists_monotone_modulus [CommRing B] (𝔪 : Ideal B)
  [CommRing S] (J : Ideal S) [IsAdicComplete J S] (f : B →+* S)
  (hcont : ∀ k : ℕ, ∃ n : ℕ, 𝔪 ^ n ≤ (J ^ k).comap f) :
  ∃ N : ℕ → ℕ, Monotone N ∧ ∀ k, 𝔪 ^ N k ≤ (J ^ k).comap f := by
  choose n hn using hcont
  refine ⟨fun k => (Finset.range (k + 1)).sup n, fun a b hab => Finset.sup_mono (Finset.range_mono (by omega)), fun k => ?_⟩
  exact (Ideal.pow_le_pow_right (Finset.le_sup (f := n) (Finset.self_mem_range_succ k))).trans (hn k)

/--
[AdicCompletion_exists_ringHom_comp_algebraMap_eq_of_forall_exists_pow_le_comap](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_AdicCompletion_exists_ringHom_comp_algebraMap_eq_of_forall_exists_pow_le_comap.lean)
-/
@[path]
private lemma main
  [CommRing B] [CommRing S]
  {𝔪 : Ideal B} {J : Ideal S} {g : B →+* S} [IsAdicComplete J S]
-- given
  (hcont : ∀ k : ℕ, ∃ n : ℕ, 𝔪 ^ n ≤ (J ^ k).comap g) :
-- imply
  ∃ ψ : AdicCompletion 𝔪 B →+* S, ψ.comp (algebraMap B (AdicCompletion 𝔪 B)) = g := by
-- proof
  obtain ⟨N, hNmono, hN⟩ := exists_monotone_modulus 𝔪 J g hcont
  let f : (k : ℕ) → AdicCompletion 𝔪 B →+* S ⧸ J ^ k := fun k =>
    (Ideal.quotientMap (J ^ k) g (hN k)).comp (evalₐ 𝔪 (N k)).toRingHom
  have hf : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow J hle).comp (f n) = f m := by
    intro m n hle
    apply RingHom.ext
    intro x
    induction x using AdicCompletion.induction_on with
    | _ a =>
      simp only [f, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, evalₐ_mk,
        Ideal.quotientMap_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
      rw [Ideal.Quotient.eq, ← map_sub]
      apply hN m
      have h := AdicCauchySequence.mk_eq_mk (hNmono hle) a
      rw [Submodule.Quotient.eq] at h
      simpa [smul_eq_mul, Ideal.mul_top] using h
  refine ⟨IsAdicComplete.liftRingHom J f hf, ?_⟩
  apply RingHom.ext
  intro b
  rw [RingHom.comp_apply]
  apply eq_of_sub_eq_zero
  apply IsHausdorff.haus (IsAdicComplete.toIsHausdorff (I := J) (R := S))
  intro k
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, IsAdicComplete.mk_liftRingHom]
  simp only [f, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, evalₐ_of, Ideal.quotientMap_mk]


-- created on 2026-10-09
-- updated on 2026-12-12
