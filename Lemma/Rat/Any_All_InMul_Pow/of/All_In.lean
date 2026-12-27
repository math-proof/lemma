import Mathlib
import Initialize.Tactic.Attr.Basic
open Polynomial


/--
[ValuationSubring_exists_mul_pow_inv_mem_of_finiteDimensional_adjoin](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_ValuationSubring_exists_mul_pow_inv_mem_of_finiteDimensional_adjoin.lean)
-/
@[path]
private lemma main
  [Field L] [Field F] [Algebra L F]
  {f : F} [FiniteDimensional (IntermediateField.adjoin L ({f} : Set F)) F]
  {u : F}
-- given
  (h : ∀ V : ValuationSubring F, (∀ a : L, algebraMap L F a ∈ V) → f ∈ V → u ∈ V) :
-- imply
  ∃ m : ℕ, ∀ V : ValuationSubring F, (∀ a : L, algebraMap L F a ∈ V) → f ∉ V →
      u * (f ^ m)⁻¹ ∈ V := by
-- proof
  classical
    set s : Set F := Set.range (algebraMap L F) ∪ {f} with hs
    have hint : IsIntegral (Algebra.adjoin L ({f} : Set F)) u := by
      have hInf := iInf_valuationSubring_superset (s := s)
      have hmem : u ∈ (integralClosure (Subring.closure s) F).toSubring := by
        rw [← hInf]
        simp only [Subring.mem_iInf]
        rintro ⟨V, hV⟩
        exact h V (fun c => hV (Or.inl ⟨c, rfl⟩)) (hV (Or.inr rfl))
      have hint0 : IsIntegral (Subring.closure s) u := hmem
      have hcl : Subring.closure s = (Algebra.adjoin L ({f} : Set F)).toSubring :=
        (Algebra.adjoin_eq_ring_closure _).symm
      refine hint0.map_of_comp_eq (Subring.inclusion hcl.le) (RingHom.id F) ?_
      ext a; exact (Subring.coe_inclusion hcl.le a).symm
    obtain ⟨p, hpmon, hpev⟩ := hint
    set pF : Polynomial F := p.map (algebraMap (Algebra.adjoin L ({f} : Set F)) F) with hpF
    have hpFmon : pF.Monic := hpmon.map _
    have hpFev : pF.eval u = 0 := by rwa [hpF, Polynomial.eval_map]
    have hrange : ∀ j, ∃ qj : Polynomial L, Polynomial.aeval f qj = (p.coeff j : F) := by
      intro j
      have hmem : (↑(p.coeff j) : F) ∈ (Polynomial.aeval (R := L) f).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (p.coeff j).2
      refine hmem
    choose qfn hqfn using hrange
    set n := pF.natDegree with hn
    have hnpn : p.natDegree = n := (hpmon.natDegree_map _).symm
    set m : ℕ := (Finset.range (n + 1)).sup (fun j => (qfn j).natDegree) with hm
    refine ⟨m, fun V hL hfV => ?_⟩
    have hf0 : f ≠ 0 := fun h0 => hfV (h0 ▸ V.zero_mem)
    have hfinv : f⁻¹ ∈ V := (V.mem_or_inv_mem f).resolve_left hfV
    set r : F := (f ^ m)⁻¹ with hr
    set qF : Polynomial F := scaleRoots pF r with hqF
    have hndqF : qF.natDegree = n := by rw [hqF, Polynomial.natDegree_scaleRoots, ← hn]
    have hqFmon : qF.Monic := by
      rwa [Polynomial.Monic, Polynomial.leadingCoeff, hndqF, hqF, coeff_scaleRoots,
        ← hn, tsub_self, pow_zero, mul_one, hn, ← Polynomial.leadingCoeff]
    have hqFev : qF.eval (r * u) = 0 := by
      have h := Polynomial.scaleRoots_eval₂_mul (RingHom.id F) u r (p := pF)
      simp only [eval₂_id, RingHom.id_apply] at h
      rw [hqF, h, hpFev, mul_zero]
    set s' : Set F := Set.range (algebraMap L F) ∪ {f⁻¹} with hs'
    set S' : Subring F := Subring.closure s' with hS'
    have hLS' : ∀ c : L, algebraMap L F c ∈ S' := fun c =>
      Subring.subset_closure (Or.inl ⟨c, rfl⟩)
    have hfinvS' : f⁻¹ ∈ S' := Subring.subset_closure (Or.inr rfl)
    have hqFcoeff : ∀ j, qF.coeff j ∈ S' := by
      intro j
      rw [hqF, coeff_scaleRoots, ← hn]
      obtain hjn | rfl | hjn := lt_trichotomy j n
      ·
        have halg : (algebraMap (Algebra.adjoin L ({f} : Set F)) F) (p.coeff j) =
            aeval f (qfn j) := (hqfn j).symm
        rw [hpF, coeff_map, halg, hr, inv_pow, ← pow_mul]
        set M := m * (n - j)
        have hjr : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        have hdeg : (qfn j).natDegree ≤ M := by
          have h1 : (qfn j).natDegree ≤ m :=
            Finset.le_sup (f := fun j => (qfn j).natDegree) hjr
          have h2 : 1 ≤ n - j := by omega
          calc
            _ ≤ m := h1
            _ = m * 1 := (mul_one m).symm
            _ ≤ m * (n - j) := Nat.mul_le_mul_left m h2
        rw [aeval_eq_sum_range, Finset.sum_mul]
        refine Subring.sum_mem _ ?_
        intro ℓ hℓ
        have hℓM : ℓ ≤ M := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)).trans hdeg
        rw [Algebra.smul_def, mul_assoc]
        refine mul_mem (hLS' _) ?_
        rw [show f ^ ℓ * (f ^ M)⁻¹ = (f⁻¹) ^ (M - ℓ) from ?_]
        · exact pow_mem hfinvS' _
        · conv_lhs => rw [show (M : ℕ) = ℓ + (M - ℓ) from (Nat.add_sub_cancel' hℓM).symm,
            pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero ℓ hf0), one_mul, ← inv_pow]
      ·
        rw [tsub_self, pow_zero, mul_one,
          show pF.coeff n = 1 from hn ▸ hpFmon]
        apply S'.one_mem
      ·
        rw [pF.coeff_eq_zero_of_natDegree_lt (hn ▸ hjn), zero_mul]
        apply S'.zero_mem
    have hint2 : u * (f^m)⁻¹ ∈ (integralClosure S' F).toSubring := by
      rw [show u * (f^m)⁻¹ = r * u by rw [hr]; ring]
      have hsub : ↑qF.coeffs ⊆ (S' : Set F) := by
        intro c hc
        obtain ⟨j, _, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
        exact hqFcoeff j
      refine ⟨qF.toSubring S' hsub, ?_, ?_⟩
      · exact (Polynomial.monic_toSubring _ _ _).mpr hqFmon
      ·
        have hmap : (algebraMap ↥S' F : ↥S' →+* F) = S'.subtype := rfl
        rwa [Polynomial.eval₂_eq_eval_map, hmap, Polynomial.map_toSubring _ _ hsub]
    rw [← iInf_valuationSubring_superset (s := s')] at hint2
    simp only [Subring.mem_iInf] at hint2
    exact hint2 ⟨V, fun x hx => hx.elim (fun ⟨c, hc⟩ => hc ▸ hL c) (fun hx => hx ▸ hfinv)⟩


-- created on 2026-10-23
