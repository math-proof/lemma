import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Initialize.Tactic.Attr.Basic


/--
Each position belongs to at most one block of a partition of `Fin n`.
-/
@[path]
private lemma main
  {n t : ℕ}
  {d : Fin n → ℕ}
  {k₁ k₂ : Fin n}
-- given
  (h_k₁ : t ∈ Finset.Ico (∑ j ∈ Finset.Iio k₁, d[j]) (∑ j ∈ Finset.Iic k₁, d[j]))
  (h_k₂ : t ∈ Finset.Ico (∑ j ∈ Finset.Iio k₂, d[j]) (∑ j ∈ Finset.Iic k₂, d[j])) :
-- imply
  k₁ = k₂ := by
-- proof
  by_contra hne
  obtain hlt | hlt := lt_or_gt_of_ne hne
  ·
    have hsub : Finset.Iic k₁ ⊆ Finset.Iio k₂ := by
      intro j hj
      rw [Finset.mem_Iic, Fin.le_def] at hj
      rw [Finset.mem_Iio, Fin.lt_def]
      exact Nat.lt_of_le_of_lt hj (Fin.lt_def.mp hlt)
    have hle : ∑ j ∈ Finset.Iic k₁, d[j] ≤ ∑ j ∈ Finset.Iio k₂, d[j] :=
      Finset.sum_le_sum_of_subset hsub
    simp only [Finset.mem_Ico] at h_k₁ h_k₂
    omega
  ·
    have hsub : Finset.Iic k₂ ⊆ Finset.Iio k₁ := by
      intro j hj
      rw [Finset.mem_Iic, Fin.le_def] at hj
      rw [Finset.mem_Iio, Fin.lt_def]
      exact Nat.lt_of_le_of_lt hj (Fin.lt_def.mp hlt)
    have hle : ∑ j ∈ Finset.Iic k₂, d[j] ≤ ∑ j ∈ Finset.Iio k₁, d[j] :=
      Finset.sum_le_sum_of_subset hsub
    simp only [Finset.mem_Ico] at h_k₁ h_k₂
    omega


-- created on 2026-10-25
