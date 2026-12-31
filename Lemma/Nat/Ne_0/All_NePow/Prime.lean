import Mathlib
import Initialize.Tactic.Attr.Basic
open Polynomial IntermediateField


/--
[KaehlerDifferential_D_ne_zero_of_forall_pow_ne](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_KaehlerDifferential_D_ne_zero_of_forall_pow_ne.lean)
-/
@[path]
private lemma main
  {k : Type u} [Field k]
  {p : ℕ} [ExpChar k p]
  {c : k}
-- given
  (h₀ : p.Prime)
  (h₃ : ∀ b : k, b ^ p ≠ c) :
-- imply
  KaehlerDifferential.D (⊥ : Subfield k) k c ≠ 0 := by
-- proof
  classical
    have : Fact p.Prime := ⟨h₀⟩
    have hchark : CharP k p := by
      cases ‹ExpChar k p› with
      | zero => exact absurd h₀ Nat.not_prime_one
      | prime hprime => assumption
    have := hchark
    set 𝒮 : Set (Set k) := {F | (∃ F' : Subfield k, (F' : Set k) = F) ∧ (∀ y : k, y ^ p ∈ F) ∧ c ∉ F} with h𝒮
    set F₀ : Subfield k := (frobenius k p).fieldRange with hF₀
    have hF₀S : (F₀ : Set k) ∈ 𝒮 := by
      refine ⟨⟨F₀, rfl⟩, fun y => ⟨y, frobenius_def p y⟩, ?_⟩
      rintro ⟨b, hb⟩
      exact h₃ b (by rw [← hb, frobenius_def])
    have hchain : ∀ C ⊆ 𝒮, IsChain (fun x1 x2 => x1 ⊆ x2) C → C.Nonempty → ∃ ub ∈ 𝒮, ∀ s ∈ C, s ⊆ ub := by
      intro C hC hCc hCne
      let T : Set (Subfield k) := {F' | (F' : Set k) ∈ C}
      have hTne : T.Nonempty := by
        obtain ⟨s, hs⟩ := hCne
        obtain ⟨⟨F', rfl⟩, -, -⟩ := hC hs
        exact ⟨F', hs⟩
      have hTdir : DirectedOn (fun x1 x2 => x1 ≤ x2) T := by
        rintro F₁ h₁ F₂ h₂
        obtain h | h := hCc.total h₁ h₂
        · exact ⟨F₂, h₂, SetLike.coe_subset_coe.mp h, le_rfl⟩
        · exact ⟨F₁, h₁, le_rfl, SetLike.coe_subset_coe.mp h⟩
      have hcoe : ((sSup T : Subfield k) : Set k) = ⋃ s ∈ T, (s : Set k) := Subfield.coe_sSup_of_directedOn hTne hTdir
      refine ⟨(sSup T : Subfield k), ⟨⟨_, rfl⟩, ?_, ?_⟩, ?_⟩
      ·
        intro y
        obtain ⟨F', hF'⟩ := hTne
        obtain ⟨-, hpow, -⟩ := hC hF'
        rw [hcoe]; exact Set.mem_biUnion hF' (hpow y)
      ·
        intro hcm
        rw [hcoe] at hcm
        obtain ⟨F', hF', hcF'⟩ := Set.mem_iUnion₂.mp hcm
        exact (hC hF').2.2 hcF'
      ·
        intro s hs
        obtain ⟨⟨F', rfl⟩, -, -⟩ := hC hs
        rw [hcoe]
        exact Set.subset_biUnion_of_mem (u := fun x : Subfield k => (x : Set k)) hs
    obtain ⟨Fset, -, hFmax⟩ := zorn_subset_nonempty 𝒮 hchain _ hF₀S
    obtain ⟨⟨F, rfl⟩, hFpow, hcF⟩ := hFmax.prop
    have hpF : ((p : ℕ) : F) = 0 :=
      (algebraMap F k).injective (by rw [map_natCast, map_zero, CharP.cast_eq_zero])
    have hpoly : ∀ y : k, (aeval y) (X ^ p - C (⟨y ^ p, hFpow y⟩ : F)) = 0 := by
      intro y; simp [sub_eq_zero]; rfl
    have hmonic : ∀ y : k, (X ^ p - C (⟨y ^ p, hFpow y⟩ : F)).Monic := fun y =>
      (monic_X_pow p).sub_of_left (by rw [degree_X_pow]; exact lt_of_le_of_lt degree_C_le (by exact_mod_cast h₀.pos))
    have hint : ∀ y : k, IsIntegral F y := fun y => ⟨_, hmonic y, by rw [← aeval_def]; exact hpoly y⟩
    have hirr : ∀ y : k, y ∉ F → Irreducible (X ^ p - C (⟨y ^ p, hFpow y⟩ : F)) := by
      intro y hy
      rw [X_pow_sub_C_irreducible_iff_of_prime h₀]
      intro b hb
      apply hy
      have hb' : ((b : F) : k) ^ p = y ^ p := by
        have := congrArg (fun z : F => (z : k)) hb; simpa using this
      rw [← frobenius_def, ← frobenius_def] at hb'
      rw [← frobenius_inj k p hb']
      apply b.2
    have hmin : ∀ y : k, y ∉ F → minpoly F y = X ^ p - C (⟨y ^ p, hFpow y⟩ : F) := fun y hy =>
      (minpoly.eq_of_irreducible_of_monic (hirr y hy) (hpoly y) (hmonic y)).symm
    have hdeg : ∀ y : k, y ∉ F → Module.finrank F F⟮y⟯ = p := by
      intro y hy
      rw [adjoin.finrank (hint y), hmin y hy, natDegree_X_pow_sub_C]
    have htop : F⟮c⟯ = ⊤ := by
      rw [eq_top_iff]
      intro a _
      if ha : a ∈ F then
        exact (F⟮c⟯).algebraMap_mem ⟨a, ha⟩
      else
        have hca : c ∈ F⟮a⟯ := by
          by_contra hca
          have hmem : ((F⟮a⟯.toSubfield : Subfield k) : Set k) ∈ 𝒮 := by
            refine ⟨⟨_, rfl⟩, fun y => ?_, hca⟩
            exact (F⟮a⟯).algebraMap_mem ⟨y ^ p, hFpow y⟩
          have hle : (F : Set k) ⊆ ((F⟮a⟯.toSubfield : Subfield k) : Set k) := fun y hy => (F⟮a⟯).algebraMap_mem ⟨y, hy⟩
          have heq := hFmax.eq_of_subset hmem hle
          have : a ∈ (F : Set k) := by rw [heq]; exact mem_adjoin_simple_self F a
          exact ha this
        have : FiniteDimensional F F⟮a⟯ := adjoin.finiteDimensional (hint a)
        have hle : F⟮c⟯ ≤ F⟮a⟯ := adjoin_simple_le_iff.mpr hca
        have heq : F⟮c⟯ = F⟮a⟯ := eq_of_le_of_finrank_eq hle (by rw [hdeg c hcF, hdeg a ha])
        rw [heq]; exact mem_adjoin_simple_self F a
    have hDF : KaehlerDifferential.D F k c ≠ 0 := by
      intro h0
      have hall : ∀ x : k, KaehlerDifferential.D F k x = 0 := by
        intro x
        have hx : x ∈ (F⟮c⟯).toSubalgebra := by rw [htop]; apply Algebra.mem_top
        rw [adjoin_simple_toSubalgebra_of_isAlgebraic (hint c).isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at hx
        obtain ⟨f, rfl⟩ := hx
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, h0, smul_zero]
      have hsub : Subsingleton Ω[k⁄F] := by
        have htop' := KaehlerDifferential.span_range_derivation F k
        have hbot : (⊤ : Submodule k Ω[k⁄F]) = ⊥ := by
          rw [← htop', Submodule.span_eq_bot]
          rintro _ ⟨x, rfl⟩; exact hall x
        refine ⟨fun a b => ?_⟩
        have ha : a ∈ (⊤ : Submodule k Ω[k⁄F]) := Submodule.mem_top
        have hb : b ∈ (⊤ : Submodule k Ω[k⁄F]) := Submodule.mem_top
        rw [hbot, Submodule.mem_bot] at ha hb
        rw [ha, hb]
      have : Algebra.FormallyUnramified F k := ⟨hsub⟩
      have hfr : Module.finrank F k = p := by rw [← IntermediateField.finrank_top', ← htop, hdeg c hcF]
      have : Module.Finite F k := Module.finite_of_finrank_pos (by rw [hfr]; apply h₀.pos)
      have : Algebra.EssFiniteType F k := inferInstance
      have := Algebra.FormallyEtale.of_formallyUnramified_of_field F k
      have hsep : Algebra.IsSeparable F k := (Algebra.FormallyEtale.iff_isSeparable F k).mp ‹_›
      have hcsep : IsSeparable F c := Algebra.IsSeparable.isSeparable F c
      rw [IsSeparable, hmin c hcF, Polynomial.Separable] at hcsep
      have hder : derivative (X ^ p - C (⟨c ^ p, hFpow c⟩ : F)) = 0 := by
        rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, hpF, C_0, zero_mul]
      rw [hder, isCoprime_zero_right] at hcsep
      have h1 := natDegree_eq_zero_of_isUnit hcsep
      rw [natDegree_X_pow_sub_C] at h1
      exact h₀.ne_zero h1
    let : Algebra (⊥ : Subfield k) F := (Subfield.inclusion (bot_le : (⊥ : Subfield k) ≤ F)).toAlgebra
    have : IsScalarTower (⊥ : Subfield k) F k := IsScalarTower.of_algebraMap_eq (fun x => rfl)
    intro h0
    apply hDF
    have := KaehlerDifferential.map_D (⊥ : Subfield k) F k k c
    rw [h0, map_zero, Algebra.algebraMap_self, RingHom.id_apply] at this
    apply this.symm


-- created on 2026-10-23
-- updated on 2027-01-01
