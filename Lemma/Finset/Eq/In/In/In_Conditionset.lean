import Abbrev.Combinatorics.Enumerative.StirlingPartition
import Lemma.Finset.Eq.In.In.Lt.Lt.EqBiUnionRange.EqSum_Card
open Finset Stirling.conditionset


@[path]
private lemma main
  {n k a : ℕ}
  {x : Fin k → Finset ℕ}
  {i₁ i₂ : Fin k}
-- given
  (h_x : x ∈ Stirling.conditionset n k)
  (h_a₁ : a ∈ x i₁)
  (h_a₂ : a ∈ x i₂) :
-- imply
  i₁ = i₂ := by
-- proof
  set w : ℕ → Finset ℕ := fun i => if h : i < k then x ⟨i, h⟩ else ∅ with hw
  have h₀ : ∑ i < k, (w i).card = n := by
    rw [← h_x.2.1, Nat.Iio_eq_range, ← Fin.sum_univ_eq_sum_range (fun i => (w i).card)]
    simp [hw]
  apply Fin.ext
  refine Eq.In.In.Lt.Lt.EqBiUnionRange.EqSum_Card (j := a) (by simpa only [Nat.Iio_eq_range] using h₀) ?_ i₁.isLt i₂.isLt ?_ ?_
  ·
    rw [← h_x.1]
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and]
    constructor
    ·
      rintro ⟨i, hi, ha⟩
      exact ⟨⟨i, hi⟩, by simpa [hw, hi] using ha⟩
    ·
      rintro ⟨i, ha⟩
      exact ⟨i, i.isLt, by simpa [hw, i.isLt] using ha⟩
  · simpa [hw] using h_a₁
  · simpa [hw] using h_a₂


-- created on 2026-10-07
