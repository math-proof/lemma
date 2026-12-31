module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Def.v1.Atlas.EllipticCurves.code.BerlekampRabin.Part3
public import Structure.BerlekampRabin.IsIrreducibleFactorization.All_IrreducibleFactors.Eq_Prod_PowFactors_Multiplicities.All_Lt0Multiplicities.All_Imp_NotAssociatedFactorsS
open Polynomial Finset BerlekampRabin
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[phi_psi](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
@[path]
private lemma main
  [Field F]
  {α β γ : F}
-- given
  (hαβ : α ≠ β)
  (hγ : γ ≠ 1) :
-- imply
  phi α β (psi α β γ) = γ := by
-- proof
  unfold phi psi
  have h1γ : (1 : F) - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  have hβα : β - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hαβ)
  have hden : β + (γ * β - α) / (1 - γ) ≠ 0 := by
    intro h
    apply hβα
    have h1 : (β + (γ * β - α) / (1 - γ)) * (1 - γ) = 0 := by rw [h, zero_mul]
    rw [add_mul, div_mul_cancel₀ _ h1γ] at h1
    linear_combination h1
  rw [div_eq_iff hden]
  field_simp
  ring


/--
[phi_psi](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
public abbrev BerlekampRabin.phi_psi := @_root_.main


/--
[psi_phi](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
@[path]
private lemma psi_phi_path
  [Field F]
  {α β δ : F}
-- given
  (hαβ : α ≠ β)
  (hβδ : β + δ ≠ 0) :
-- imply
  psi α β (phi α β δ) = δ := by
-- proof
  unfold phi psi
  have hne1 : (α + δ) / (β + δ) ≠ 1 := by
    intro h; exact hαβ (add_right_cancel (div_eq_one_iff_eq hβδ |>.mp h))
  have h1φ : 1 - (α + δ) / (β + δ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne1)
  rw [div_eq_iff h1φ]
  field_simp
  ring


/--
[psi_phi](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
public abbrev BerlekampRabin.psi_phi := @_root_.psi_phi_path


/--
[phi_ne_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
@[path]
private lemma phi_ne_one_path
  [Field F]
  {α β δ : F}
-- given
  (hαβ : α ≠ β)
  (hβδ : β + δ ≠ 0) :
-- imply
  phi α β δ ≠ 1 := by
-- proof
  unfold phi
  intro h; exact hαβ (add_right_cancel (div_eq_one_iff_eq hβδ |>.mp h))


/--
[phi_ne_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
public abbrev BerlekampRabin.phi_ne_one := @_root_.phi_ne_one_path


/--
[psi_add_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
@[path]
private lemma psi_add_ne_zero_path
  [Field F]
  {α β γ : F}
-- given
  (hαβ : α ≠ β)
  (hγ : γ ≠ 1) :
-- imply
  β + psi α β γ ≠ 0 := by
-- proof
  unfold psi
  intro h
  have h1γ : (1 : F) - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  have : (β + (γ * β - α) / (1 - γ)) * (1 - γ) = 0 := by rw [h, zero_mul]
  rw [add_mul, div_mul_cancel₀ _ h1γ] at this
  exact (sub_ne_zero.mpr (Ne.symm hαβ)) (by linear_combination this)


/--
[psi_add_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
public abbrev BerlekampRabin.psi_add_ne_zero := @_root_.psi_add_ne_zero_path


/--
[card_pow_eq_const_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
@[path]
private lemma card_pow_eq_const_le_path
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {s : ℕ}
  {c : F}
-- given
  (hs : 0 < s) :
-- imply
  (Finset.univ.filter (fun x : F => x ^ s = c)).card ≤ s := by
-- proof
  have hp : (X ^ s - C c : F[X]) ≠ 0 := by
    intro h; have := congr_arg natDegree h
    rw [natDegree_X_pow_sub_C, natDegree_zero] at this; omega
  have hinc : Finset.univ.filter (fun x : F => x ^ s = c) ⊆
      (X ^ s - C c : F[X]).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C,
        sub_eq_zero]
    exact (mem_filter.mp hx).2
  calc (Finset.univ.filter (fun x : F => x ^ s = c)).card
      ≤ (X ^ s - C c : F[X]).roots.toFinset.card := card_le_card hinc
    _ ≤ (X ^ s - C c : F[X]).roots.card := Multiset.toFinset_card_le _
    _ ≤ (X ^ s - C c : F[X]).natDegree := card_roots' _
    _ = s := natDegree_X_pow_sub_C


/--
[card_pow_eq_const_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
public abbrev BerlekampRabin.card_pow_eq_const_le := @_root_.card_pow_eq_const_le_path


/--
[card_pow_eq_neg_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
@[path]
private lemma card_pow_eq_neg_one_path
  [Field F]
  [Fintype F]
  [DecidableEq F]
-- given
  (hF : ringChar F ≠ 2) :
-- imply
  (Finset.univ.filter (fun x : F => x ^ (Fintype.card F / 2) = -1)).card = Fintype.card F / 2 := by
-- proof
  have hq_odd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hs_pos : 0 < Fintype.card F / 2 := Nat.div_pos (by omega) (by norm_num)
  have hone_ne : (1 : F) ≠ -1 := (Ring.neg_one_ne_one_of_char_ne_two hF).symm
  have hA_le := card_pow_eq_const_le_path (F := F) (s := Fintype.card F / 2) (c := 1) hs_pos
  have hB_le := card_pow_eq_const_le_path (F := F) (s := Fintype.card F / 2) (c := -1) hs_pos
  suffices h : (Finset.univ.filter (fun x : F => x ^ (Fintype.card F / 2) = 1)).card +
      (Finset.univ.filter (fun x : F => x ^ (Fintype.card F / 2) = -1)).card =
      Fintype.card F - 1 by omega
  have hAB_union : (Finset.univ.filter (fun x : F => x ^ (Fintype.card F / 2) = 1)) ∪
      (Finset.univ.filter (fun x : F => x ^ (Fintype.card F / 2) = -1)) =
      Finset.univ.erase 0 := by
    ext x
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, ne_eq]
    constructor
    · intro hx
      refine ⟨fun hx0 => ?_, trivial⟩
      subst hx0
      rcases hx with h | h
      · exact zero_ne_one (show (0 : F) = 1 by rwa [zero_pow hs_pos.ne'] at h)
      · exact (neg_ne_zero.mpr (one_ne_zero (α := F)))
          (show (0 : F) = -1 by rwa [zero_pow hs_pos.ne'] at h).symm
    · exact fun ⟨hne, _⟩ => FiniteField.pow_dichotomy hF hne
  have hAB_disj : Disjoint (Finset.univ.filter (fun x : F => x ^ (Fintype.card F / 2) = 1))
      (Finset.univ.filter (fun x : F => x ^ (Fintype.card F / 2) = -1)) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2; exact hone_ne (h1 ▸ h2)
  rw [← card_union_of_disjoint hAB_disj, hAB_union, card_erase_of_mem (mem_univ 0),
      card_univ]


/--
[card_pow_eq_neg_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
public abbrev BerlekampRabin.card_pow_eq_neg_one := @_root_.card_pow_eq_neg_one_path


/--
[rabin_card_differentTypeSet](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
@[path]
private lemma rabin_card_differentTypeSet_path
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {α β : F}
-- given
  (hF : ringChar F ≠ 2)
  (hαβ : α ≠ β) :
-- imply
  (differentTypeSet F α β).card = Fintype.card F / 2 := by
-- proof
  set s := Fintype.card F / 2 with hs_def
  set S := differentTypeSet F α β with hS_def
  set T := Finset.univ.filter (fun γ : F => γ ^ s = -1)
  have hT_card : T.card = s := card_pow_eq_neg_one_path hF
  have hone_ne : (1 : F) ≠ -1 := (Ring.neg_one_ne_one_of_char_ne_two hF).symm
  have hs_pos : 0 < s := by
    have := FiniteField.odd_card_of_char_ne_two hF
    have := Fintype.one_lt_card (α := F)
    omega
  rw [← hT_card]
  apply Finset.card_bij (fun δ _ => phi α β δ)
  ·
    intro δ hδ
    have hmem : δ ∈ Finset.univ.filter (fun δ => DifferentType F (α + δ) (β + δ)) := hδ
    rw [Finset.mem_filter] at hmem
    simp only [Finset.mem_univ, true_and] at hmem
    simp only [DifferentType] at hmem
    obtain ⟨hαδ, hβδ, hne⟩ := hmem
    simp only [T, mem_filter, mem_univ, true_and]
    unfold phi
    rw [div_pow]


    rcases FiniteField.pow_dichotomy hF hαδ with ha | ha <;>
      rcases FiniteField.pow_dichotomy hF hβδ with hb | hb
    · exact absurd (ha ▸ hb.symm) hne
    · rw [ha, hb]; ring
    · rw [ha, hb]; simp [div_one]

    · exact absurd (ha ▸ hb.symm) hne

  ·
    intro δ₁ hδ₁ δ₂ hδ₂ hφ
    have hmem₁ : δ₁ ∈ Finset.univ.filter (fun δ => DifferentType F (α + δ) (β + δ)) := hδ₁
    have hmem₂ : δ₂ ∈ Finset.univ.filter (fun δ => DifferentType F (α + δ) (β + δ)) := hδ₂
    rw [Finset.mem_filter] at hmem₁ hmem₂
    simp only [Finset.mem_univ, true_and] at hmem₁ hmem₂
    simp only [DifferentType] at hmem₁ hmem₂
    clear hδ₁ hδ₂
    have hβδ₁ : β + δ₁ ≠ 0 := (hmem₁.2).1
    have hβδ₂ : β + δ₂ ≠ 0 := (hmem₂.2).1
    have h1 := psi_phi_path (α := α) (β := β) (δ := δ₁) hαβ hβδ₁
    have h2 := psi_phi_path (α := α) (β := β) (δ := δ₂) hαβ hβδ₂
    rw [← h1, ← h2, hφ]
  ·
    intro γ hγ
    simp only [T, mem_filter, mem_univ, true_and] at hγ
    have hγ_ne_1 : γ ≠ 1 := by
      intro h; rw [h, one_pow] at hγ; exact hone_ne hγ
    have hγ_ne_0 : γ ≠ 0 := by
      intro h; rw [h, zero_pow hs_pos.ne'] at hγ
      exact (neg_ne_zero.mpr (one_ne_zero (α := F))) hγ.symm
    refine ⟨psi α β γ, ?_, ?_⟩
    ·
      change psi α β γ ∈ Finset.univ.filter (fun δ => DifferentType F (α + δ) (β + δ))
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [DifferentType]
      have hβψ := psi_add_ne_zero_path (α := α) (β := β) (γ := γ) hαβ hγ_ne_1
      constructor
      ·
        intro h

        have : phi α β (psi α β γ) = 0 := by
          unfold phi; rw [h, zero_div]
        rw [main (α := α) (β := β) (γ := γ) hαβ hγ_ne_1] at this
        exact hγ_ne_0 this
      constructor
      · exact hβψ
      ·
        intro heq


        have hphipsi : phi α β (psi α β γ) = γ := main (α := α) (β := β) (γ := γ) hαβ hγ_ne_1
        have hrat : (α + psi α β γ) ^ s / (β + psi α β γ) ^ s = γ ^ s := by
          rw [← div_pow]
          show phi α β (psi α β γ) ^ s = γ ^ s
          rw [hphipsi]

        rw [heq, div_self (pow_ne_zero _ hβψ)] at hrat

        rw [hγ] at hrat
        exact hone_ne hrat

    ·
      exact main (α := α) (β := β) (γ := γ) hαβ hγ_ne_1


/--
[rabin_card_differentTypeSet](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
public abbrev BerlekampRabin.rabin_card_differentTypeSet := @_root_.rabin_card_differentTypeSet_path


/--
[berlekampRabinStep_root_of_g](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
@[path]
private lemma berlekampRabinStep_root_of_g_path
  {F : Type*}
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {g : F[X]}
  {δ : F}
  {r : F}
-- given
  (hr : (berlekampRabinStep F g δ).IsRoot r) :
-- imply
  g.IsRoot r :=
-- proof
  hr.dvd (EuclideanDomain.gcd_dvd_left g _)


/--
[berlekampRabinStep_root_of_g](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
public abbrev BerlekampRabin.berlekampRabinStep_root_of_g := @_root_.berlekampRabinStep_root_of_g_path


/--
[berlekampRabinInit_root_of_f](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
@[path]
private lemma berlekampRabinInit_root_of_f_path
  {F : Type*}
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {f : F[X]}
  {r : F}
-- given
  (hr : (berlekampRabinInit F f).IsRoot r) :
-- imply
  f.IsRoot r :=
-- proof
  hr.dvd (EuclideanDomain.gcd_dvd_left f _)


/--
[berlekampRabinInit_root_of_f](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
public abbrev BerlekampRabin.berlekampRabinInit_root_of_f := @_root_.berlekampRabinInit_root_of_f_path


/--
[berlekampRabinInit_root_complete](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
@[path]
private lemma berlekampRabinInit_root_complete_path
  {F : Type*}
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {f : F[X]}
  {r : F}
-- given
  (hr : f.IsRoot r) :
-- imply
  (berlekampRabinInit F f).IsRoot r := by
-- proof
  unfold berlekampRabinInit
  have hrf : (X - C r) ∣ f := dvd_iff_isRoot.mpr hr
  have hrxq : (X - C r) ∣ (X ^ Fintype.card F - X : F[X]) := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X]
    exact sub_eq_zero.mpr (FiniteField.pow_card r)
  have hrgcd : (X - C r) ∣ EuclideanDomain.gcd f (X ^ Fintype.card F - X) :=
    EuclideanDomain.dvd_gcd hrf hrxq
  rw [IsRoot.def]
  exact dvd_iff_isRoot.mp hrgcd


/--
[berlekampRabinInit_root_complete](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
public abbrev BerlekampRabin.berlekampRabinInit_root_complete := @_root_.berlekampRabinInit_root_complete_path


/--
[berlekampRabinStep_shift_pow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
@[path]
private lemma berlekampRabinStep_shift_pow_path
  {F : Type*}
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {g : F[X]}
  {δ : F}
  {r : F}
-- given
  (hr : (berlekampRabinStep F g δ).IsRoot r) :
-- imply
  (r + δ) ^ (Fintype.card F / 2) = 1 := by
-- proof
  have h2 := hr.dvd (EuclideanDomain.gcd_dvd_right g _)
  rw [IsRoot.def, eval_sub, eval_one, eval_pow, eval_add, eval_X, eval_C,
      sub_eq_zero] at h2
  exact h2


/--
[berlekampRabinStep_shift_pow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
public abbrev BerlekampRabin.berlekampRabinStep_shift_pow := @_root_.berlekampRabinStep_shift_pow_path


/--
[extractRoot_isRoot](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
@[path]
private lemma extractRoot_isRoot_path
  {F : Type*}
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {g : F[X]}
-- given
  (hg : g.natDegree = 1)
  (hm : g.Monic) :
-- imply
  g.IsRoot (extractRoot F g) := by
-- proof
  have hlc : g.leadingCoeff = 1 := hm
  rw [extractRoot, hlc, div_one]
  rw [IsRoot.def]
  have hg_eq : g = X + C (g.coeff 0) := by
    have h1 : g.coeff 1 = 1 := by
      rw [← hlc, Polynomial.leadingCoeff]
      congr 1; omega
    ext n
    match n with
    | 0 => simp
    | 1 => simp [coeff_X, h1]
    | n + 2 =>
      have : g.coeff (n + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this, coeff_X]
  rw [hg_eq]
  simp [eval_add, eval_X, eval_C]
set_option linter.unusedSectionVars false in


/--
[extractRoot_isRoot](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
public abbrev BerlekampRabin.extractRoot_isRoot := @_root_.extractRoot_isRoot_path


/--
[chooseFactor_root_of_g](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
@[path]
private lemma chooseFactor_root_of_g_path
  {F : Type*}
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {r : F}
-- given
  (g h : F[X])
  (hd : h ∣ g)
  (hr : (chooseFactor F g h).IsRoot r) :
-- imply
  g.IsRoot r := by
-- proof
  unfold chooseFactor at hr
  split_ifs at hr
  · exact hr.dvd hd
  · exact hr.dvd (EuclideanDomain.div_dvd_of_dvd hd)
  · exact hr


/--
[chooseFactor_root_of_g](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
public abbrev BerlekampRabin.chooseFactor_root_of_g := @_root_.chooseFactor_root_of_g_path


/--
[sq_dvd_imp_dvd_gcd_derivative](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
@[path]
private lemma sq_dvd_imp_dvd_gcd_derivative_path
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {g f : F[X]}
-- given
  (h : g ^ 2 ∣ f) :
-- imply
  g ∣ EuclideanDomain.gcd f (Polynomial.derivative f) := by
-- proof
  apply EuclideanDomain.dvd_gcd
  · exact dvd_trans (dvd_pow_self g (by norm_num : (2 : ℕ) ≠ 0)) h
  · have := Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd h
    simpa using this


/--
[sq_dvd_imp_dvd_gcd_derivative](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
public abbrev BerlekampRabin.sq_dvd_imp_dvd_gcd_derivative := @_root_.sq_dvd_imp_dvd_gcd_derivative_path


/--
[irreducible_sq_dvd_iff_dvd_gcd_derivative](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
@[path]
private lemma irreducible_sq_dvd_iff_dvd_gcd_derivative_path
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {g f : F[X]}
-- given
  (hg : Irreducible g) :
-- imply
  g ^ 2 ∣ f ↔ g ∣ EuclideanDomain.gcd f (Polynomial.derivative f) := by
-- proof
  constructor
  · exact sq_dvd_imp_dvd_gcd_derivative_path
  · intro h
    have hgf : g ∣ f := dvd_trans h (EuclideanDomain.gcd_dvd_left f _)
    have hgf' : g ∣ Polynomial.derivative f :=
      dvd_trans h (EuclideanDomain.gcd_dvd_right f _)
    obtain ⟨q, hfq⟩ := hgf
    rw [hfq, derivative_mul] at hgf'
    have hgdq : g ∣ Polynomial.derivative g * q := by
      have h1 : g ∣ g * Polynomial.derivative q := dvd_mul_right g _
      rw [add_comm] at hgf'
      exact (dvd_add_right h1).mp hgf'
    have hgsep : g.Separable := PerfectField.separable_of_irreducible hg
    have hgq : g ∣ q := hgsep.dvd_of_dvd_mul_left hgdq
    rw [hfq, sq]
    exact mul_dvd_mul_left g hgq
set_option linter.unusedSectionVars false in


/--
[irreducible_sq_dvd_iff_dvd_gcd_derivative](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
public abbrev BerlekampRabin.irreducible_sq_dvd_iff_dvd_gcd_derivative := @_root_.irreducible_sq_dvd_iff_dvd_gcd_derivative_path


/--
[finite_field_separable_iff_squarefree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
@[path]
private lemma finite_field_separable_iff_squarefree_path
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {f : F[X]} :
-- imply
  f.Separable ↔ Squarefree f :=
-- proof
  PerfectField.separable_iff_squarefree
set_option linter.unusedSectionVars false in


/--
[finite_field_separable_iff_squarefree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
public abbrev BerlekampRabin.finite_field_separable_iff_squarefree := @_root_.finite_field_separable_iff_squarefree_path


/--
[yunInit_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
@[path]
private lemma yunInit_dvd_path
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {f : F[X]} :
-- imply
  EuclideanDomain.gcd f (Polynomial.derivative f) ∣ f :=
-- proof
  EuclideanDomain.gcd_dvd_left f _


/--
[yunInit_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
public abbrev BerlekampRabin.yunInit_dvd := @_root_.yunInit_dvd_path


/--
[equalDegreeSplitStep_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
@[path]
private lemma equalDegreeSplitStep_dvd_path
  {F : Type*}
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {g u : F[X]}
  {j : ℕ} :
-- imply
  equalDegreeSplitStep F g u j ∣ g := by
-- proof
  unfold equalDegreeSplitStep
  simp only
  split_ifs <;> [exact EuclideanDomain.gcd_dvd_left g u;
    exact EuclideanDomain.gcd_dvd_left g _; exact dvd_refl g]


/--
[equalDegreeSplitStep_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
public abbrev BerlekampRabin.equalDegreeSplitStep_dvd := @_root_.equalDegreeSplitStep_dvd_path


/--
[equalDegreeSplitStep_root_of_g](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
@[path]
private lemma equalDegreeSplitStep_root_of_g_path
  {F : Type*}
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {g u : F[X]}
  {j : ℕ}
  {r : F}
-- given
  (hr : (equalDegreeSplitStep F g u j).IsRoot r) :
-- imply
  g.IsRoot r :=
-- proof
  hr.dvd (equalDegreeSplitStep_dvd_path (F := F) (g := g) (u := u) (j := j))


/--
[equalDegreeSplitStep_root_of_g](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
public abbrev BerlekampRabin.equalDegreeSplitStep_root_of_g := @_root_.equalDegreeSplitStep_root_of_g_path


/--
[distinctDegreeStep_fst_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/BerlekampRabin.lean)
-/
@[path]
private lemma distinctDegreeStep_fst_dvd_path
  {F : Type*}
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {g : F[X]}
  {j : ℕ} :
-- imply
  (distinctDegreeStep F g j).1 ∣ g :=
-- proof
  EuclideanDomain.gcd_dvd_left g _


-- created on 2026-10-23
-- updated on 2026-12-30