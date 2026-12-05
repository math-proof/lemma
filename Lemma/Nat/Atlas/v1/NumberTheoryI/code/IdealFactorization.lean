module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.NumberTheoryI.code.IdealFactorization.Part3
open IsDedekindDomain
open scoped nonZeroDivisors


/--
[finsuppProd_primeIdealPow_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/IdealFactorization.lean)
-/
@[path]
private lemma main
  [CommRing R]
  [Field K]
  [Algebra R K]
  [IsFractionRing R K]
  [IsDedekindDomain R]
  {exps : HeightOneSpectrum R →₀ ℤ} :
-- imply
  exps.prod (fun v e => (v.asIdeal : FractionalIdeal R⁰ K) ^ e) ≠ 0 := by
-- proof
  apply finsuppProd_primeIdealPow_ne_zero K exps

/--
[finsuppProd_countFinsupp_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/IdealFactorization.lean)
-/
@[path]
private lemma finsupp_prod_count_finsupp_aux
  [CommRing R]
  [Field K]
  [Algebra R K]
  [IsFractionRing R K]
  [IsDedekindDomain R]
  {I : (FractionalIdeal R⁰ K)ˣ} :
-- imply
  (countFinsupp K I).prod (fun v e => (v.asIdeal : FractionalIdeal R⁰ K) ^ e) = (I : FractionalIdeal R⁰ K) := by
-- proof
  apply finsuppProd_countFinsupp_eq K I

/--
[fractionalIdeal_mulEquiv_finsupp_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/IdealFactorization.lean)
-/
@[path]
private lemma fractional_ideal_mul_equiv_apply_aux
  [CommRing R]
  [Field K]
  [Algebra R K]
  [IsFractionRing R K]
  [IsDedekindDomain R]
  {I : (FractionalIdeal R⁰ K)ˣ}
  {v : HeightOneSpectrum R} :
-- imply
  (Multiplicative.toAdd (fractionalIdeal_mulEquiv_finsupp K I)) v = FractionalIdeal.count K v (I : FractionalIdeal R⁰ K) := by
-- proof
  apply fractionalIdeal_mulEquiv_finsupp_apply K I v

/--
[fractionalIdeal_mulEquiv_finsupp_symm_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/IdealFactorization.lean)
-/
@[path]
private lemma fractional_ideal_mul_equiv_symm_aux
  [CommRing R]
  [Field K]
  [Algebra R K]
  [IsFractionRing R K]
  [IsDedekindDomain R]
  {exps : HeightOneSpectrum R →₀ ℤ} :
-- imply
  ((fractionalIdeal_mulEquiv_finsupp K).symm (Multiplicative.ofAdd exps) : FractionalIdeal R⁰ K) = exps.prod (fun v e => (v.asIdeal : FractionalIdeal R⁰ K) ^ e) := by
-- proof
  apply fractionalIdeal_mulEquiv_finsupp_symm_apply K exps


-- created on 2026-10-23
-- updated on 2026-12-05
