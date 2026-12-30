import Mathlib
import Initialize.Tactic.Attr.Basic

open PrimeSpectrum

/--
[PrimeSpectrum_exists_locallyConstant_forall_apply_eq_iff](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_PrimeSpectrum_exists_locallyConstant_forall_apply_eq_iff.lean)
-/
@[path]
private lemma main
  [CommRing R] [Fintype ι]
  {e : ι → R}
-- given
  (h₀ : CompleteOrthogonalIdempotents e) :
-- imply
  ∃ f : LocallyConstant (PrimeSpectrum R) ι,
      ∀ (i : ι) (x : PrimeSpectrum R), f x = i ↔ e i ∉ x.asIdeal := by
-- proof
  classical

  have hex : ∀ x : PrimeSpectrum R, ∃ i, e i ∉ x.asIdeal := by
    intro x
    by_contra! h
    have : (∑ i, e i) ∈ x.asIdeal := x.asIdeal.sum_mem fun i _ => h i
    rw [h₀.complete] at this
    exact x.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr this)
  have huniq : ∀ (x : PrimeSpectrum R) (i j : ι), e i ∉ x.asIdeal → e j ∉ x.asIdeal → i = j := by
    intro x i j hi hj
    by_contra hij
    have : e i * e j ∈ x.asIdeal := by rw [h₀.ortho hij]; exact x.asIdeal.zero_mem
    rcases x.isPrime.mem_or_mem this with h | h
    · exact hi h
    · exact hj h
  choose g hg using hex
  have hchar : ∀ (i : ι) (x : PrimeSpectrum R), g x = i ↔ e i ∉ x.asIdeal :=
    fun i x => ⟨fun h => h ▸ hg x, fun h => huniq x _ _ (hg x) h⟩
  refine ⟨⟨g, ?_⟩, hchar⟩

  refine (IsLocallyConstant.iff_isOpen_fiber).mpr fun i => ?_
  have : g ⁻¹' {i} = (basicOpen (e i) : Set (PrimeSpectrum R)) := by
    ext x; simpa using hchar i x
  rw [this]
  exact (basicOpen (e i)).isOpen


-- created on 2026-10-05
-- updated on 2026-12-30
