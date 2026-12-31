import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.v1.Atlas.AlgebraicGeometryI.code.Lec20NormalCodim2
open PrimeSpectrum


/--
[normal_codim2_extension](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec20NormalCodim2.lean)
-/
@[path]
private lemma normal_codim2_extension
  {R : Type*}
  [CommRing R]
  [IsDomain R]
  [IsNoetherianRing R]
  [IsIntegrallyClosed R]
  {K : Type*}
  [Field K]
  [Algebra R K]
  [IsFractionRing R K]
  {I : Ideal R}
-- given
  (hI : 2 ≤ I.height) :
-- imply
  (⨅ (p : PrimeSpectrum R) (_ : ¬ (I ≤ p.asIdeal)), Localization.subalgebra.ofField K p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors) = ⊥ := by
-- proof
  sorry
private lemma normal_codim2_extension_mem
  {R : Type*}
  [CommRing R]
  [IsDomain R]
  [IsNoetherianRing R]
  [IsIntegrallyClosed R]
  {K : Type*}
  [Field K]
  [Algebra R K]
  [IsFractionRing R K]
  {I : Ideal R}
  {x : K}
-- given
  (hI : 2 ≤ I.height)
  (hx : ∀ (p : PrimeSpectrum R), ¬ (I ≤ p.asIdeal) → x ∈ Localization.subalgebra.ofField K p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors) :
-- imply
  x ∈ Set.range (algebraMap R K) := by
-- proof
  sorry


-- created on 2026-10-23
-- updated on 2026-12-31
