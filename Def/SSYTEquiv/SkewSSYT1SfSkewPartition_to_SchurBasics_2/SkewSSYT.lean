module
public import Theorem.Combinatorics.Young.SSYTEquiv
public import Def.SSYTEquiv.ProdNPartitionS.SkewPartition
@[expose] public section


/-- Convert from SymmetricFunctions.SkewSSYT to SchurBasics.SkewSSYT. -/
def SSYTEquiv.toSchurBasicsSkewSSYT {N : ℕ} [NeZero N] {s : SymmetricFunctions.SkewPartition N}
    (T : SymmetricFunctions.SkewSSYT s) :
    SkewSSYT (sfSkewPartition_to_SchurBasics s).1 (sfSkewPartition_to_SchurBasics s).2 := {
  entry := fun c =>
    if h : s.inner.parts c.1 ≤ c.2 ∧ c.2 < s.outer.parts c.1 then
      T.entries c.1 ⟨c.2 - s.inner.parts c.1, by omega⟩
    else
      0,
  support := fun c hc => by
    rw [mem_skewYoungDiagram] at hc
    simp only [sfSkewPartition_to_SchurBasics, sfNPartition_to_SchurBasics_parts] at hc
    push Not at hc
    by_cases h1 : s.inner.parts c.1 ≤ c.2
    · have h2 := hc h1
      simp only [h1, Nat.not_lt.mpr h2, and_false, ↓reduceDIte]
    · simp only [h1, false_and, ↓reduceDIte],
  row_weak := fun i j₁ j₂ hj₁ hj₂ hlt => by
    rw [mem_skewYoungDiagram] at hj₁ hj₂
    simp only [sfSkewPartition_to_SchurBasics, sfNPartition_to_SchurBasics_parts] at hj₁ hj₂
    have hcond₁ : s.inner.parts i ≤ j₁ ∧ j₁ < s.outer.parts i := hj₁
    have hcond₂ : s.inner.parts i ≤ j₂ ∧ j₂ < s.outer.parts i := hj₂
    simp only [hcond₁, hcond₂, and_self, ↓reduceDIte]
    have hk₁_lt : j₁ - s.inner.parts i < s.outer.parts i - s.inner.parts i := by omega
    have hk₂_lt : j₂ - s.inner.parts i < s.outer.parts i - s.inner.parts i := by omega
    have hjk : (⟨j₁ - s.inner.parts i, hk₁_lt⟩ : Fin _) ≤ ⟨j₂ - s.inner.parts i, hk₂_lt⟩ := by
      simp only [Fin.le_def]; omega
    exact T.rowWeak i ⟨j₁ - s.inner.parts i, hk₁_lt⟩ ⟨j₂ - s.inner.parts i, hk₂_lt⟩ hjk,
  col_strict := fun i₁ i₂ j hj₁ hj₂ hi => by
    rw [mem_skewYoungDiagram] at hj₁ hj₂
    simp only [sfSkewPartition_to_SchurBasics, sfNPartition_to_SchurBasics_parts] at hj₁ hj₂
    have hcond₁ : s.inner.parts i₁ ≤ j ∧ j < s.outer.parts i₁ := hj₁
    have hcond₂ : s.inner.parts i₂ ≤ j ∧ j < s.outer.parts i₂ := hj₂
    simp only [hcond₁, hcond₂, and_self, ↓reduceDIte]
    have hk₁_lt : j - s.inner.parts i₁ < s.outer.parts i₁ - s.inner.parts i₁ := by omega
    have hk₂_lt : j - s.inner.parts i₂ < s.outer.parts i₂ - s.inner.parts i₂ := by omega
    -- Need to show T.entries i₁ k₁ < T.entries i₂ k₂
    -- where k₁ = j - s.inner.parts i₁ and k₂ = j - s.inner.parts i₂
    -- The column condition: s.inner.parts i₁ + k₁ = s.inner.parts i₂ + k₂ = j
    have hcol_eq : s.inner.parts i₁ + (j - s.inner.parts i₁) =
                   s.inner.parts i₂ + (j - s.inner.parts i₂) := by omega
    exact T.colStrict_nonadjacent i₁ i₂ hi ⟨j - s.inner.parts i₁, hk₁_lt⟩
      ⟨j - s.inner.parts i₂, hk₂_lt⟩ hcol_eq,
  }

