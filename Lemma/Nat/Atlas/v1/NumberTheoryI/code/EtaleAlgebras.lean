module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open Polynomial IntermediateField Field
open IntermediateField Field
open IntermediateField
open Field
open scoped TensorProduct
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[separable_polynomial_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma main
  [CommSemiring K]
  {f : K[X]} :
-- imply
  f.Separable ↔ IsCoprime f (derivative f) :=
-- proof
  Iff.rfl


/--
[separable_polynomial_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev EtaleAlgebras.separable_polynomial_def := @_root_.main



/--
[isSeparable_extension_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma isSeparable_extension_def_path
  {F : Type*}
  {K : Type*}
  [CommRing F]
  [Ring K]
  [Algebra F K] :
-- imply
  Algebra.IsSeparable F K ↔ ∀ x : K, IsSeparable F x :=
-- proof
  Algebra.isSeparable_def F K


/--
[isSeparable_extension_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev EtaleAlgebras.isSeparable_extension_def := @_root_.isSeparable_extension_def_path



/--
[irreducible_not_separable_iff_derivative_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma irreducible_not_separable_iff_derivative_eq_zero_path
  [Field K]
  {f : K[X]}
-- given
  (hf : Irreducible f) :
-- imply
  ¬f.Separable ↔ derivative f = 0 := by
-- proof
  constructor
  ·

    intro hinsep
    by_contra hf'
    apply hinsep

    apply EuclideanDomain.isCoprime_of_dvd
    · rintro ⟨-, h⟩; exact hf' h
    ·
      intro g hg_not_unit _ hg_dvd_f hg_dvd_f'

      obtain ⟨p, hp⟩ := hg_dvd_f
      rcases hf.isUnit_or_isUnit hp with hu | hu
      · exact hg_not_unit hu
      ·
        have hf_dvd_f' : f ∣ derivative f := by
          obtain ⟨u, rfl⟩ := hu
          exact dvd_trans (hp ▸ Units.mul_right_dvd.mpr dvd_rfl) hg_dvd_f'

        exact absurd (natDegree_le_of_dvd hf_dvd_f' hf')
          (not_le.mpr (natDegree_derivative_lt (mt derivative_of_natDegree_zero hf')))
  ·
    intro hf' hsep
    rw [Polynomial.Separable, hf'] at hsep
    exact hf.not_isUnit (isCoprime_zero_right.mp hsep)

section Corollary_4_5


/--
[irreducible_not_separable_iff_derivative_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev EtaleAlgebras.irreducible_not_separable_iff_derivative_eq_zero := @_root_.irreducible_not_separable_iff_derivative_eq_zero_path


/--
[irreducible_eq_expand_separable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma irreducible_eq_expand_separable_path
  [Field K]
  {f : K[X]}
-- given
  (hf : Irreducible f) :
-- imply
  ∃ (n : ℕ) (g : K[X]), Irreducible g ∧ g.Separable ∧ expand K ((ringChar K) ^ n) g = f := by
-- proof
  have hchar : CharP K (ringChar K) := ringChar.charP K
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp
  ·
    obtain ⟨n, g, hg_sep, hgf⟩ := exists_separable_of_irreducible (ringChar K) hf hp.ne_zero
    refine ⟨n, g, ?_, hg_sep, hgf⟩
    have hpos : 0 < (ringChar K) ^ n := pow_pos hp.pos n
    have := isLocalHom_expand K hpos
    exact Irreducible.of_map (f := expand K ((ringChar K) ^ n)) (by rwa [hgf])
  ·
    have : CharZero K := by rw [hp] at hchar; exact CharP.charP_to_charZero K
    rw [hp]
    exact ⟨0, f, hf, hf.separable, by simp [expand_one]⟩

end Corollary_4_5
section Corollary_4_6


/--
[irreducible_eq_expand_separable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev irreducible_eq_expand_separable := @_root_.irreducible_eq_expand_separable_path

/--
[isSeparable_of_charZero_of_isAlgebraic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma isSeparable_of_charZero_of_isAlgebraic_path
  {K : Type*}
  [Field K]
  [CharZero K]
  {L : Type*}
  [Field L]
  [Algebra K L]
  [Algebra.IsAlgebraic K L] :
-- imply
  Algebra.IsSeparable K L :=
-- proof
  ⟨fun x => (minpoly.irreducible (Algebra.IsIntegral.isIntegral x)).separable⟩
end Corollary_4_6
noncomputable section SimpleExtensionDegree
open IntermediateField Field
variable (K : Type*) (L : Type*) [Field K] [Field L] [Algebra K L]


/--
[isSeparable_of_charZero_of_isAlgebraic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev isSeparable_of_charZero_of_isAlgebraic := @_root_.isSeparable_of_charZero_of_isAlgebraic_path

/--
[algHom_card_eq_roots](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma algHom_card_eq_roots_path
  (K : Type*)
  (L : Type*)
  [Field K]
  [Field L]
  [Algebra K L]
  {α : L}
-- given
  (halg : IsAlgebraic K α) :
-- imply
  finSepDegree K K⟮α⟯ = (minpoly K α).natSepDegree :=
-- proof
  finSepDegree_adjoin_simple_eq_natSepDegree K L halg


/--
[algHom_card_eq_roots](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev algHom_card_eq_roots := @_root_.algHom_card_eq_roots_path

/--
[algHom_card_le_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma algHom_card_le_finrank_path
  (K : Type*)
  (L : Type*)
  [Field K]
  [Field L]
  [Algebra K L]
  {α : L}
-- given
  (halg : IsAlgebraic K α) :
-- imply
  finSepDegree K K⟮α⟯ ≤ Module.finrank K K⟮α⟯ :=
-- proof
  finSepDegree_adjoin_simple_le_finrank K L α halg


/--
[algHom_card_le_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev algHom_card_le_finrank := @_root_.algHom_card_le_finrank_path

/--
[algHom_card_eq_finrank_iff_separable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma algHom_card_eq_finrank_iff_separable_path
  (K : Type*)
  (L : Type*)
  [Field K]
  [Field L]
  [Algebra K L]
  {α : L}
-- given
  (halg : IsAlgebraic K α) :
-- imply
  finSepDegree K K⟮α⟯ = Module.finrank K K⟮α⟯ ↔ IsSeparable K α :=
-- proof
  finSepDegree_adjoin_simple_eq_finrank_iff K L α halg


/--
[algHom_card_eq_finrank_iff_separable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev algHom_card_eq_finrank_iff_separable := @_root_.algHom_card_eq_finrank_iff_separable_path

/--
[algHom_card_properties](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma algHom_card_properties_path
  {K : Type*}
  {L : Type*}
  [Field K]
  [Field L]
  [Algebra K L]
  {α : L}
-- given
  (halg : IsAlgebraic K α) :
-- imply
  finSepDegree K K⟮α⟯ = (minpoly K α).natSepDegree ∧ finSepDegree K K⟮α⟯ ≤ Module.finrank K K⟮α⟯ ∧ (finSepDegree K K⟮α⟯ = Module.finrank K K⟮α⟯ ↔ IsSeparable K α) :=
-- proof
  ⟨algHom_card_eq_roots_path K L halg,
    algHom_card_le_finrank_path K L halg,
    algHom_card_eq_finrank_iff_separable_path K L halg⟩


/--
[algHom_card_properties](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev algHom_card_properties := @_root_.algHom_card_properties_path

/--
[separable_degree_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma separable_degree_def_path
  {K : Type*}
  {L : Type*}
  [Field K]
  [Field L]
  [Algebra K L] :
-- imply
  finSepDegree K L = Nat.card (Emb K L) :=
-- proof
  rfl
end SimpleExtensionDegree
noncomputable section Theorem_4_9


/--
[separable_degree_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev separable_degree_def := @_root_.separable_degree_def_path

/--
[exists_ringHom_extension_of_isAlgClosed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma exists_ringHom_extension_of_isAlgClosed_path
  {K : Type*}
  {L : Type*}
  [Field K]
  [Field L]
  [Algebra K L]
  {K L Ω : Type*}
  [Field K]
  [Field L]
  [Field Ω]
  [Algebra K L]
  [Algebra.IsAlgebraic K L]
  [IsAlgClosed Ω]
  {φ_K : K →+* Ω} :
-- imply
  ∃ φ_L : L →+* Ω, φ_L.comp (algebraMap K L) = φ_K := by
-- proof
  let : Algebra K Ω := φ_K.toAlgebra
  let φ_L : L →ₐ[K] Ω := IsAlgClosed.lift
  exact ⟨φ_L.toRingHom, by ext x; exact φ_L.commutes x⟩

end Theorem_4_9
noncomputable section
open IntermediateField


/--
[exists_ringHom_extension_of_isAlgClosed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev exists_ringHom_extension_of_isAlgClosed := @_root_.exists_ringHom_extension_of_isAlgClosed_path

/--
[mem_separableClosure_iff_isSeparable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma mem_separableClosure_iff_isSeparable_path
  {K : Type*}
  {L : Type*}
  [Field K]
  [Field L]
  [Algebra K L]
  {K L : Type*}
  [Field K]
  [Field L]
  [Algebra K L]
  {x : L} :
-- imply
  x ∈ separableClosure K L ↔ IsSeparable K x :=
-- proof
  mem_separableClosure_iff


/--
[mem_separableClosure_iff_isSeparable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev mem_separableClosure_iff_isSeparable := @_root_.mem_separableClosure_iff_isSeparable_path

/--
[algebraic_isSeparable_of_perfectField](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma algebraic_isSeparable_of_perfectField_path
  {K : Type*}
  {L : Type*}
  [Field K]
  [Field L]
  [Algebra K L]
  {K L : Type*}
  [Field K]
  [Field L]
  [Algebra K L]
  [Algebra.IsAlgebraic K L]
  [PerfectField K] :
-- imply
  Algebra.IsSeparable K L :=
-- proof
  Algebra.IsAlgebraic.isSeparable_of_perfectField


/--
[algebraic_isSeparable_of_perfectField](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev algebraic_isSeparable_of_perfectField := @_root_.algebraic_isSeparable_of_perfectField_path

/--
[perfectField_iff_frobenius_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma perfectField_iff_frobenius_surjective_path
  {K : Type*}
  {L : Type*}
  [Field K]
  [Field L]
  [Algebra K L]
  {K : Type*}
  [Field K]
  {p : ℕ}
  [Fact p.Prime]
  [CharP K p] :
-- imply
  PerfectField K ↔ Function.Surjective (frobenius K p) := by
-- proof
  have : ExpChar K p := ExpChar.prime (Fact.out)
  constructor
  · intro h
    have := PerfectField.toPerfectRing (K := K) p
    exact surjective_frobenius K p
  · intro h
    have := PerfectRing.ofSurjective K p h
    exact PerfectRing.toPerfectField K p


/--
[perfectField_iff_frobenius_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev perfectField_iff_frobenius_surjective := @_root_.perfectField_iff_frobenius_surjective_path

/--
[finiteField_perfectField](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma finiteField_perfectField_path
  {K : Type*}
  {L : Type*}
  [Field K]
  [Field L]
  [Algebra K L]
  {K : Type*}
  [Field K]
  [Finite K] :
-- imply
  PerfectField K :=
-- proof
  PerfectField.ofFinite


/--
[finiteField_perfectField](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev finiteField_perfectField := @_root_.finiteField_perfectField_path

/--
[sepClosed_iff_splits_separable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma sepClosed_iff_splits_separable_path
  {K : Type*}
  {L : Type*}
  [Field K]
  [Field L]
  [Algebra K L]
  {K : Type*}
  [Field K] :
-- imply
  IsSepClosed K ↔ ∀ f : K[X], f.Separable → f.Splits :=
-- proof
  ⟨fun _ f hf => IsSepClosed.splits_of_separable f hf, fun h => ⟨h⟩⟩


/--
[sepClosed_iff_splits_separable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev sepClosed_iff_splits_separable := @_root_.sepClosed_iff_splits_separable_path

/--
[isPurelyInseparable_iff_finSepDegree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma isPurelyInseparable_iff_finSepDegree_path
  {K : Type*}
  {L : Type*}
  [Field K]
  [Field L]
  [Algebra K L]
  {K L : Type*}
  [Field K]
  [Field L]
  [Algebra K L] :
-- imply
  IsPurelyInseparable K L ↔ Field.finSepDegree K L = 1 :=
-- proof
  isPurelyInseparable_iff_finSepDegree_eq_one K L
end
open Field
noncomputable section
universe u v w
variable (K' : Type u) (F : Type v) (L : Type w)
  [Field K'] [Field F] [Field L]
  [Algebra K' F] [Algebra K' L] [Algebra F L] [IsScalarTower K' F L]
section Lemma_4_10


/--
[isPurelyInseparable_iff_finSepDegree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev isPurelyInseparable_iff_finSepDegree := @_root_.isPurelyInseparable_iff_finSepDegree_path

/--
[hom_count_mul_tower](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma hom_count_mul_tower_path
  [FiniteDimensional K' F]
  [FiniteDimensional F L] :
-- imply
  finSepDegree K' F * finSepDegree F L = finSepDegree K' L := by
-- proof
  have : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.of_finite F L
  exact finSepDegree_mul_finSepDegree_of_isAlgebraic K' F L

end Lemma_4_10
section Corollary_4_11


/--
[hom_count_mul_tower](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev hom_count_mul_tower := @_root_.hom_count_mul_tower_path

/--
[separable_degree_mul_tower](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma separable_degree_mul_tower_path
  [FiniteDimensional K' F]
  [FiniteDimensional F L] :
-- imply
  finSepDegree K' F * finSepDegree F L = finSepDegree K' L :=
-- proof
  hom_count_mul_tower_path K' F L
end Corollary_4_11
end
noncomputable section Inseparable_Decomposition
open Polynomial IntermediateField Field


/--
[separable_degree_mul_tower](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev separable_degree_mul_tower := @_root_.separable_degree_mul_tower_path

/--
[purelyInseparable_prime_degree_structure](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma purelyInseparable_prime_degree_structure_path
  {K : Type*}
  {L : Type*}
  [Field K]
  [Field L]
  [Algebra K L]
  {_K' : Type u}
  {_F : Type v}
  {_L : Type w}
  {K L : Type*}
  [Field K]
  [Field L]
  [Algebra K L]
  {p : ℕ}
  [Fact p.Prime]
  [CharP K p]
  [IsPurelyInseparable K L]
  [FiniteDimensional K L]
-- given
  (hdeg : Module.finrank K L = p) :
-- imply
  ∃ (α : L) (a : K), minpoly K α = X ^ p - C a ∧ (∀ b : K, b ^ p ≠ a) ∧ K⟮α⟯ = ⊤ := by
-- proof
  have hp : p.Prime := Fact.out

  have hne : (⊥ : IntermediateField K L) ≠ ⊤ := by
    intro h
    have : Module.finrank K L = 1 := by rw [← finrank_top', ← h, IntermediateField.finrank_bot]
    linarith [hp.one_lt]
  obtain ⟨α, -, hα_not_bot⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne bot_le hne)
  have : ExpChar K p := ExpChar.prime hp

  obtain ⟨n, a, hmin⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C K p α
  have hα_int : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hmin_deg : (minpoly K α).natDegree = p ^ n := by
    rw [hmin, natDegree_sub_C, natDegree_X_pow]

  have hdvd : p ^ n ∣ p := by
    have : Module.finrank K K⟮α⟯ ∣ Module.finrank K L :=
      ⟨Module.finrank (↥K⟮α⟯) L, (Module.finrank_mul_finrank K (↥K⟮α⟯) L).symm⟩
    rw [adjoin.finrank hα_int, hmin_deg, hdeg] at this
    exact this
  have hα_not_in_range : α ∉ Set.range (algebraMap K L) := by
    intro ⟨c, hc⟩
    exact hα_not_bot (IntermediateField.mem_bot.mpr ⟨c, hc⟩)
  have hdeg_gt1 : 1 < p ^ n := by
    by_contra h
    push Not at h
    have heq1 : p ^ n = 1 := le_antisymm h (Nat.one_le_pow n p hp.pos)
    exact hα_not_in_range (minpoly.natDegree_eq_one_iff.mp (hmin_deg.trans heq1))

  have hn : n = 1 := by
    rcases n with _ | m
    · simp at hdeg_gt1
    rcases m with _ | k
    · rfl
    exfalso
    have h1 : p * p ≤ p ^ (k + 2) := by
      calc p * p = p ^ 2 := (sq p).symm
      _ ≤ p ^ (k + 2) := Nat.pow_le_pow_right hp.pos (by omega)
    have h2 : p ^ (k + 2) ≤ p := Nat.le_of_dvd hp.pos hdvd
    nlinarith [hp.two_le]
  subst hn; simp only [pow_one] at hmin ⊢

  have htop : K⟮α⟯ = ⊤ := by
    rw [primitive_element_iff_minpoly_natDegree_eq K α]
    rw [hmin, natDegree_sub_C, natDegree_X_pow, hdeg]

  have ha : ∀ b : K, b ^ p ≠ a := by
    intro b hb
    have hirr := minpoly.irreducible hα_int
    rw [hmin] at hirr
    have heq : X ^ p - C a = (X - C b) ^ p := by
      rw [sub_pow_expChar]
      congr 1
      rw [← hb, map_pow]
    rw [heq] at hirr
    exact not_irreducible_pow hp.ne_one hirr
  exact ⟨α, a, hmin, ha, htop⟩


/--
[purelyInseparable_prime_degree_structure](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev purelyInseparable_prime_degree_structure := @_root_.purelyInseparable_prime_degree_structure_path

/--
[separableClosure_isPurelyInseparable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma separableClosure_isPurelyInseparable_path
  {K : Type*}
  {L : Type*}
  [Field K]
  [Field L]
  [Algebra K L]
  {_K' : Type u}
  {_F : Type v}
  {_L : Type w}
  {K L : Type*}
  [Field K]
  [Field L]
  [Algebra K L]
  [Algebra.IsAlgebraic K L] :
-- imply
  IsPurelyInseparable (separableClosure K L) L :=
-- proof
  separableClosure.isPurelyInseparable K L


/--
[separableClosure_isPurelyInseparable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev separableClosure_isPurelyInseparable := @_root_.separableClosure_isPurelyInseparable_path

/--
[separableClosure_decomposition](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma separableClosure_decomposition_path
  {K : Type*}
  {L : Type*}
  [Field K]
  [Field L]
  [Algebra K L]
  {_K' : Type u}
  {_F : Type v}
  {_L : Type w}
  {K L : Type*}
  [Field K]
  [Field L]
  [Algebra K L]
  [Algebra.IsAlgebraic K L] :
-- imply
  Algebra.IsSeparable K (separableClosure K L) ∧ IsPurelyInseparable (separableClosure K L) L ∧ ∀ (F : IntermediateField K L), Algebra.IsSeparable K F → IsPurelyInseparable F L → F = separableClosure K L := by
-- proof
  refine ⟨separableClosure.isSeparable K L, separableClosure.isPurelyInseparable K L, ?_⟩
  intro F hF_sep hF_insep
  exact @eq_separableClosure K L _ _ _ F hF_sep hF_insep


/--
[separableClosure_decomposition](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev separableClosure_decomposition := @_root_.separableClosure_decomposition_path

/--
[finInsepDegree_eq_expChar_pow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma finInsepDegree_eq_expChar_pow_path
  {K : Type*}
  {L : Type*}
  [Field K]
  [Field L]
  [Algebra K L]
  {_K' : Type u}
  {_F : Type v}
  {_L : Type w}
  {K L : Type*}
  [Field K]
  [Field L]
  [Algebra K L]
  [FiniteDimensional K L]
  {q : ℕ}
  [ExpChar K q] :
-- imply
  ∃ n : ℕ, finInsepDegree K L = q ^ n :=
-- proof
  finInsepDegree_eq_pow K L q
end Inseparable_Decomposition
noncomputable section EtaleBaseChange
open scoped TensorProduct


/--
[finInsepDegree_eq_expChar_pow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev finInsepDegree_eq_expChar_pow := @_root_.finInsepDegree_eq_expChar_pow_path

/--
[etale_base_change](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma etale_base_change_path
  {K K' : Type*}
  [Field K]
  [Field K']
  [Algebra K K']
  {L : Type*}
  [CommRing L]
  [Algebra K L]
  [Algebra.Etale K L]
  [Module.Finite K L] :
-- imply
  Algebra.Etale K' (K' ⊗[K] L) :=
-- proof
  inferInstance


/--
[etale_base_change](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev etale_base_change := @_root_.etale_base_change_path

/--
[etale_finite_base_change](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma etale_finite_base_change_path
  {K K' : Type*}
  [Field K]
  [Field K']
  [Algebra K K']
  {L : Type*}
  [CommRing L]
  [Algebra K L]
  [Algebra.Etale K L]
  [Module.Finite K L] :
-- imply
  Module.Finite K' (K' ⊗[K] L) :=
-- proof
  inferInstance


/--
[etale_finite_base_change](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev etale_finite_base_change := @_root_.etale_finite_base_change_path

/--
[etale_base_change_finrank_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma etale_base_change_finrank_eq_path
  {K K' : Type*}
  [Field K]
  [Field K']
  [Algebra K K']
  {L : Type*}
  [CommRing L]
  [Algebra K L]
  [Algebra.Etale K L]
  [Module.Finite K L] :
-- imply
  Module.finrank K L = Module.finrank K' (K' ⊗[K] L) := by
-- proof
  have : Module.Free K L := inferInstance
  exact (Module.finrank_baseChange (S := K) (R := K')).symm


/--
[etale_base_change_finrank_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev etale_base_change_finrank_eq := @_root_.etale_base_change_finrank_eq_path

/--
[etale_base_change_bundle](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma etale_base_change_bundle_path
  {K K' : Type*}
  [Field K]
  [Field K']
  [Algebra K K']
  {L : Type*}
  [CommRing L]
  [Algebra K L]
  [Algebra.Etale K L]
  [Module.Finite K L] :
-- imply
  Algebra.Etale K' (K' ⊗[K] L) ∧ Module.Finite K' (K' ⊗[K] L) ∧ Module.finrank K L = Module.finrank K' (K' ⊗[K] L) :=
-- proof
  ⟨etale_base_change_path, etale_finite_base_change_path, etale_base_change_finrank_eq_path⟩


/--
[etale_base_change_bundle](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
public abbrev etale_base_change_bundle := @_root_.etale_base_change_bundle_path

/--
[semisimple_iff_reduced](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/EtaleAlgebras.lean)
-/
@[path]
private lemma semisimple_iff_reduced_path
  {K : Type*}
  {L : Type*}
  [Field K]
  [Field L]
  [Algebra K L]
  {_K' : Type u}
  {_F : Type v}
  {_L : Type w}
  {K : Type*}
  [Field K]
  {A : Type*}
  [CommRing A]
  [Algebra K A]
  [Module.Finite K A] :
-- imply
  IsSemisimpleRing A ↔ IsReduced A := by
-- proof
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  constructor
  · intro _; infer_instance
  · intro _; exact IsArtinianRing.isSemisimpleRing_of_isReduced A

end EtaleBaseChange


-- created on 2026-10-23
-- updated on 2026-12-30