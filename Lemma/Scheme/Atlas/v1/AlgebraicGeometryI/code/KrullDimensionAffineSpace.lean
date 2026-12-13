module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open Ideal


public abbrev ringKrullDim_mvPolynomial_field
  [Field k]
  {n : ℕ} :
  ringKrullDim (MvPolynomial (Fin n) k) = n := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing]
  simp

/--
[ringKrullDim_mvPolynomial_field](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/KrullDimensionAffineSpace.lean)
-/
@[path]
private lemma main
  [Field k]
  {n : ℕ} :
-- imply
  ringKrullDim (MvPolynomial (Fin n) k) = n :=
-- proof
  ringKrullDim_mvPolynomial_field

public abbrev dim_eq_of_ringEquiv
  [CommSemiring R]
  [CommSemiring S]
  {e : R ≃+* S} :
  ringKrullDim R = ringKrullDim S :=
  ringKrullDim_eq_of_ringEquiv e

/--
[dim_eq_of_ringEquiv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/KrullDimensionAffineSpace.lean)
-/
@[path]
private lemma dim_eq_of_ringEquiv_aux
  [CommSemiring R]
  [CommSemiring S]
  {e : R ≃+* S} :
-- imply
  ringKrullDim R = ringKrullDim S :=
-- proof
  dim_eq_of_ringEquiv (e := e)

public abbrev PrimeSpectrum.zeroLocus_prime_eq_Ici
  [CommRing R]
  {p : Ideal R} [p.IsPrime] :
  PrimeSpectrum.zeroLocus (p : Set R) = Set.Ici (⟨p, inferInstance⟩ : PrimeSpectrum R) := by
  ext q
  simp [PrimeSpectrum.mem_zeroLocus, Set.mem_Ici]
  rfl

/--
[PrimeSpectrum.zeroLocus_prime_eq_Ici](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/KrullDimensionAffineSpace.lean)
-/
@[path]
private lemma zeroLocus_prime_eq_Ici
  [CommRing R]
  {p : Ideal R} [p.IsPrime] :
-- imply
  PrimeSpectrum.zeroLocus (p : Set R) = Set.Ici (⟨p, inferInstance⟩ : PrimeSpectrum R) :=
-- proof
  PrimeSpectrum.zeroLocus_prime_eq_Ici

public abbrev ringKrullDim_quotient_prime_eq_coheight
  [CommRing R]
  {p : Ideal R} [p.IsPrime] :
  ringKrullDim (R ⧸ p) = ↑(Order.coheight (⟨p, inferInstance⟩ : PrimeSpectrum R)) := by
  rw [Order.coheight_eq_krullDim_Ici, ← PrimeSpectrum.zeroLocus_prime_eq_Ici]
  exact Order.krullDim_eq_of_orderIso p.primeSpectrumQuotientOrderIsoZeroLocus

/--
[ringKrullDim_quotient_prime_eq_coheight](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/KrullDimensionAffineSpace.lean)
-/
@[path]
private lemma ringKrullDim_quotient_prime_eq_coheight_aux
  [CommRing R]
  {p : Ideal R} [p.IsPrime] :
-- imply
  ringKrullDim (R ⧸ p) = ↑(Order.coheight (⟨p, inferInstance⟩ : PrimeSpectrum R)) :=
-- proof
  ringKrullDim_quotient_prime_eq_coheight

public abbrev height_add_ringKrullDim_quotient_le
  [CommRing R]
  [Nontrivial R]
  {p : Ideal R} [p.IsPrime] :
  ↑p.height + ringKrullDim (R ⧸ p) ≤ ringKrullDim R := by
  let P : PrimeSpectrum R := ⟨p, inferInstance⟩
  rw [P.height_eq_orderHeight, ringKrullDim_quotient_prime_eq_coheight]
  change ↑(Order.height P) + ↑(Order.coheight P) ≤ ringKrullDim R
  rw [← WithBot.coe_add]
  unfold ringKrullDim
  rw [Order.krullDim_eq_iSup_height_add_coheight_of_nonempty (α := PrimeSpectrum R)]
  exact WithBot.coe_le_coe.mpr (le_iSup (fun a => Order.height a + Order.coheight a) P)

/--
[height_add_ringKrullDim_quotient_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/KrullDimensionAffineSpace.lean)
-/
@[path]
private lemma height_add_ringKrullDim_quotient_le_aux
  [CommRing R]
  [Nontrivial R]
  {p : Ideal R} [p.IsPrime] :
-- imply
  ↑p.height + ringKrullDim (R ⧸ p) ≤ ringKrullDim R :=
-- proof
  height_add_ringKrullDim_quotient_le


-- created on 2026-10-23
-- updated on 2026-12-13
