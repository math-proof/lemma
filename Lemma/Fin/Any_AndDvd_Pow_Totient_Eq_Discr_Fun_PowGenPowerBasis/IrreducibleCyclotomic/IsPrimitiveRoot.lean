import Mathlib
import Initialize.Tactic.Attr.Basic
open Polynomial Algebra IsCyclotomicExtension


/--
[IsCyclotomicExtension_exists_int_dvd_pow_totient_and_algebraMap_eq_discr_powerBasis](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_IsCyclotomicExtension_exists_int_dvd_pow_totient_and_algebraMap_eq_discr_powerBasis.lean)
-/

private lemma isIntegral_aeval_int {L : Type v} [CommRing L]
  {ζ : L}
-- given
  (h₀ : IsIntegral ℤ ζ) (g : ℤ[X]) :
-- imply
  IsIntegral ℤ (aeval ζ g) := by
-- proof
  have hmem : aeval ζ g ∈ Algebra.adjoin ℤ ({ζ} : Set L) := Polynomial.aeval_mem_adjoin_singleton ℤ ζ
  have hgen : ∀ x ∈ ({ζ} : Set L), IsIntegral ℤ x := fun x hx => by
    simpa only [Set.mem_singleton_iff.mp hx] using h₀
  have : Algebra.IsIntegral ℤ (Algebra.adjoin ℤ ({ζ} : Set L)) := Algebra.IsIntegral.adjoin hgen
  have h : IsIntegral ℤ (⟨aeval ζ g, hmem⟩ : Algebra.adjoin ℤ ({ζ} : Set L)) := Algebra.IsIntegral.isIntegral _
  refine h.map (Algebra.adjoin ℤ ({ζ} : Set L)).val

private lemma prod_embeddings_aeval_eq
  [NeZero (n : ℕ)]
  {K : Type u} [Field K]
  {L : Type v} {ζ : L} [Field L] [Algebra K L] [IsCyclotomicExtension {n} K L] [FiniteDimensional K L]
  {E : Type w} [Field E] [Algebra K E]
-- given
  (h₀ : IsPrimitiveRoot ζ n) (h₁ : Irreducible (cyclotomic n K)) (g : ℤ[X]) :
-- imply
  (∏ σ : L →ₐ[K] E, σ (aeval ζ g)) = ∏ μ ∈ primitiveRoots n E, aeval μ g := by
-- proof
  classical
  let e := h₀.embeddingsEquivPrimitiveRoots E h₁
  rw [← Finset.prod_coe_sort (primitiveRoots n E)]
  refine Fintype.prod_equiv e _ _ fun σ => ?_
  rw [IsPrimitiveRoot.embeddingsEquivPrimitiveRoots_apply_coe]
  show σ.toRingHom.toIntAlgHom (aeval ζ g) = _
  rw [← Polynomial.aeval_algHom_apply]
  rfl

private lemma exists_int_norm_aeval
  [NeZero (n : ℕ)]
  {K : Type u} [Field K] [CharZero K]
  {L : Type v} {ζ : L} [Field L] [Algebra K L] [IsCyclotomicExtension {n} K L]
  {L₀ : Type w} {ζ₀ : L₀} [Field L₀] [Algebra ℚ L₀] [IsCyclotomicExtension {n} ℚ L₀]
-- given
  (h₀ : IsPrimitiveRoot ζ n) (h₁ : Irreducible (cyclotomic n K))
  (h₂ : IsPrimitiveRoot ζ₀ n) (g : ℤ[X]) :
-- imply
  ∃ D : ℤ, algebraMap ℤ K D = Algebra.norm K (aeval ζ g) ∧
    algebraMap ℤ ℚ D = Algebra.norm ℚ (aeval ζ₀ g) := by
-- proof
  classical
  have : FiniteDimensional K L := IsCyclotomicExtension.finiteDimensional {n} K L
  have : Algebra.IsSeparable K L := IsCyclotomicExtension.isSeparable {n} K L
  have h₁₀ : Irreducible (cyclotomic n ℚ) := cyclotomic.irreducible_rat (NeZero.pos n)
  have : FiniteDimensional ℚ L₀ := IsCyclotomicExtension.finiteDimensional {n} ℚ L₀
  have : Algebra.IsSeparable ℚ L₀ := IsCyclotomicExtension.isSeparable {n} ℚ L₀
  have hint : IsIntegral ℤ (Algebra.norm ℚ (aeval ζ₀ g)) :=
    Algebra.isIntegral_norm ℚ (isIntegral_aeval_int (h₂.isIntegral (NeZero.pos n)) g)
  obtain ⟨D, hD⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨D, ?_, hD⟩
  let E := AlgebraicClosure L
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  apply (algebraMap K E).injective
  have h1 : algebraMap K E (Algebra.norm K (aeval ζ g)) = ∏ μ ∈ primitiveRoots n E, aeval μ g := by
    rw [Algebra.norm_eq_prod_embeddings K E]
    convert prod_embeddings_aeval_eq (E := E) h₀ h₁ g
    rfl
  have h2 : algebraMap ℚ E (Algebra.norm ℚ (aeval ζ₀ g)) = ∏ μ ∈ primitiveRoots n E, aeval μ g := by
    rw [Algebra.norm_eq_prod_embeddings ℚ E]
    convert prod_embeddings_aeval_eq (K := ℚ) (L := L₀) (ζ := ζ₀) (E := E) h₂ h₁₀ g
    rfl
  rw [h1, ← h2, ← hD, eq_intCast, eq_intCast, map_intCast, map_intCast]

private lemma exists_int_dvd_pow_totient_and_algebraMap_eq_discr
  [NeZero (n : ℕ)]
  {K : Type u} [Field K] [CharZero K]
  {L : Type v} {ζ : L} [Field L] [Algebra K L] [IsCyclotomicExtension {n} K L]
-- given
  (h₀ : IsPrimitiveRoot ζ n) (h₁ : Irreducible (cyclotomic n K)) :
-- imply
  ∃ D : ℤ, D ∣ (n : ℤ) ^ n.totient ∧
    algebraMap ℤ K D = Algebra.discr K (fun i : Fin (h₀.powerBasis K).dim => (h₀.powerBasis K).gen ^ (i : ℕ)) := by
-- proof
  classical
  have : FiniteDimensional K L := IsCyclotomicExtension.finiteDimensional {n} K L
  have : Algebra.IsSeparable K L := IsCyclotomicExtension.isSeparable {n} K L
  have hn : 0 < n := NeZero.pos n
  let L₀ := CyclotomicField n ℚ
  have hcyc : IsCyclotomicExtension {n} ℚ L₀ := CyclotomicField.isCyclotomicExtension n ℚ
  let ζ₀ : L₀ := zeta n ℚ L₀
  have h₂ : IsPrimitiveRoot ζ₀ n := zeta_spec n ℚ L₀
  have h₁₀ : Irreducible (cyclotomic n ℚ) := cyclotomic.irreducible_rat hn
  have : FiniteDimensional ℚ L₀ := IsCyclotomicExtension.finiteDimensional {n} ℚ L₀
  have : Algebra.IsSeparable ℚ L₀ := IsCyclotomicExtension.isSeparable {n} ℚ L₀
  set Φ := cyclotomic n ℤ with hΦ
  set g₁ := derivative Φ with hg₁
  set g₂ := ∏ d ∈ n.properDivisors, cyclotomic d ℤ with hg₂
  have hprod : g₂ * Φ = X ^ n - 1 := by
    rw [hg₂, hΦ, mul_comm, ← prod_cyclotomic_eq_X_pow_sub_one hn ℤ, ← Nat.cons_self_properDivisors hn.ne', Finset.prod_cons]
  have hder : derivative g₂ * Φ + g₂ * g₁ = C (n : ℤ) * X ^ (n - 1) := by
    rw [hg₁, ← derivative_mul, hprod, derivative_sub, derivative_X_pow, derivative_one, sub_zero]
  have hΦζ₀ : aeval ζ₀ Φ = 0 := by
    have h := h₂.isRoot_cyclotomic hn
    rwa [IsRoot.def, ← map_cyclotomic_int n L₀, eval_map, ← algebraMap_int_eq, ← aeval_def] at h
  have key₀ : aeval ζ₀ g₂ * aeval ζ₀ g₁ = (n : L₀) * ζ₀ ^ (n - 1) := by
    have h := congrArg (aeval ζ₀) hder
    rwa [map_add, map_mul, map_mul, hΦζ₀, mul_zero, zero_add, map_mul, aeval_C, aeval_X_pow, map_natCast] at h
  obtain ⟨D₁, hD₁K, hD₁ℚ⟩ := exists_int_norm_aeval (L₀ := L₀) (ζ₀ := ζ₀) h₀ h₁ h₂ g₁
  obtain ⟨D₂, -, hD₂ℚ⟩ := exists_int_norm_aeval (L₀ := L₀) (ζ₀ := ζ₀) h₀ h₁ h₂ g₂
  obtain ⟨D₀, -, hD₀ℚ⟩ := exists_int_norm_aeval (L₀ := L₀) (ζ₀ := ζ₀) h₀ h₁ h₂ X
  rw [aeval_X] at hD₀ℚ
  have hfin₀ : Module.finrank ℚ L₀ = n.totient := IsCyclotomicExtension.finrank L₀ h₁₀
  have hcast : ∀ D : ℤ, (D : ℚ) = algebraMap ℤ ℚ D := fun D => (eq_intCast _ _).symm
  have hnormrel : Algebra.norm ℚ (aeval ζ₀ g₂) * Algebra.norm ℚ (aeval ζ₀ g₁) = (n : ℚ) ^ n.totient * Algebra.norm ℚ ζ₀ ^ (n - 1) := by
    have h := congrArg (Algebra.norm ℚ) key₀
    rw [map_mul, map_mul, map_pow] at h
    rw [h, ← hfin₀]
    congr 1
    have : (n : L₀) = algebraMap ℚ L₀ (n : ℚ) := by rw [map_natCast]
    rw [this, Algebra.norm_algebraMap]
  have hrel : D₂ * D₁ = (n : ℤ) ^ n.totient * D₀ ^ (n - 1) := by
    apply Int.cast_injective (α := ℚ)
    rwa [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_natCast, hcast, hcast, hcast, hD₂ℚ, hD₁ℚ, hD₀ℚ]
  have hD₀u : IsUnit D₀ := by
    have h1 : (D₀ : ℚ) ^ n = 1 := by
      rw [hcast, hD₀ℚ, ← map_pow, h₂.pow_eq_one, map_one]
    have h2 : D₀ ^ n = 1 := by exact_mod_cast h1
    refine IsUnit.of_pow_eq_one h2 hn.ne'
  have hdvd : D₁ ∣ (n : ℤ) ^ n.totient := by
    have : D₁ ∣ (n : ℤ) ^ n.totient * D₀ ^ (n - 1) := ⟨D₂, by rw [← hrel, mul_comm]⟩
    exact (IsUnit.dvd_mul_right (hD₀u.pow _)).mp this
  have hdisc : Algebra.discr K (fun i : Fin (h₀.powerBasis K).dim => (h₀.powerBasis K).gen ^ (i : ℕ)) =
      (-1) ^ (n.totient * (n.totient - 1) / 2) * algebraMap ℤ K D₁ := by
    rw [← PowerBasis.coe_basis, Algebra.discr_powerBasis_eq_norm, IsCyclotomicExtension.finrank L h₁, hD₁K]
    congr 2
    rw [IsPrimitiveRoot.powerBasis_gen, ← h₀.minpoly_eq_cyclotomic_of_irreducible h₁, ← map_cyclotomic_int,
      derivative_map, ← algebraMap_int_eq, aeval_map_algebraMap]
  refine ⟨(-1) ^ (n.totient * (n.totient - 1) / 2) * D₁, ?_, ?_⟩
  · exact (IsUnit.mul_left_dvd (isUnit_one.neg.pow _)).mpr hdvd
  · rw [hdisc, map_mul, map_pow, map_neg, map_one]

@[path]
private lemma exists_unit_algebraMap_eq_discr_powerBasis
  [NeZero (n : ℕ)]
  {R : Type w} [CommRing R]
  {K : Type u} [Field K] [CharZero K] [Algebra R K]
  {L : Type v} {ζ : L} [Field L] [Algebra K L] [IsCyclotomicExtension {n} K L]
-- given
  (h₀ : IsUnit ((n : ℕ) : R))
  (h₁ : IsPrimitiveRoot ζ n) (h₂ : Irreducible (cyclotomic n K)) :
-- imply
  ∃ d : Rˣ, algebraMap R K (d : R) = Algebra.discr K (fun i : Fin (h₁.powerBasis K).dim => (h₁.powerBasis K).gen ^ (i : ℕ)) := by
-- proof
  obtain ⟨D, hdvd, hD⟩ := exists_int_dvd_pow_totient_and_algebraMap_eq_discr h₁ h₂
  have hu : IsUnit ((D : ℤ) : R) := by
    obtain ⟨c, hc⟩ := hdvd
    have : ((n : ℕ) : R) ^ n.totient = (D : R) * (c : R) := by exact_mod_cast congrArg (Int.cast : ℤ → R) hc
    exact isUnit_of_mul_isUnit_left (this ▸ h₀.pow _)
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec, map_intCast, ← hD, eq_intCast]
@[path]
private lemma main
  [NeZero (n : ℕ)]
  {K : Type u} [Field K] [CharZero K]
  {L : Type v} [Field L] [Algebra K L] [IsCyclotomicExtension {n} K L]
  {ζ : L}
-- given
  (h₀ : IsPrimitiveRoot ζ n)
  (h₁ : Irreducible (cyclotomic n K)) :
-- imply
  ∃ D : ℤ, D ∣ (n : ℤ) ^ n.totient ∧
      algebraMap ℤ K D = Algebra.discr K (fun i : Fin (h₀.powerBasis K).dim => (h₀.powerBasis K).gen ^ (i : ℕ)) :=
-- proof
  exists_int_dvd_pow_totient_and_algebraMap_eq_discr h₀ h₁


-- created on 2026-10-23
-- updated on 2026-12-22
