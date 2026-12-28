module
public import Structure.Combinatorics.Enumerative.Partition.PentagonalJacobi
@[expose] public section
open AlgebraicCombinatorics


/-- Construct a state from a pair (P, N) of finite subsets of ℕ.
- P represents the nonnegative levels in the state (n ∈ P means n ∈ S.levels)
- N represents the negative levels that are MISSING from the state
  (n ∈ N means -(n+1) ∉ S.levels) -/
def Finset.fromFinsetPair (P N : Finset ℕ) : State :=
  State.mk
    {p : Level | (p ≥ 0 ∧ p.toNat ∈ P) ∨ (p < 0 ∧ ((-p - 1).toNat) ∉ N)}
    (by
      have hP : Set.Finite ((fun n : ℕ => (n : ℤ)) '' (P : Set ℕ)) := P.finite_toSet.image _
      apply Set.Finite.subset hP
      intro p ⟨hp_nonneg, hp_in⟩
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe] at hp_in ⊢
      rcases hp_in with ⟨_, hp_P⟩ | ⟨hp_neg, _⟩
      · use p.toNat, hp_P; exact Int.toNat_of_nonneg hp_nonneg
      · linarith)
    (by
      have hN : Set.Finite ((fun n : ℕ => -(n : ℤ) - 1) '' (N : Set ℕ)) := N.finite_toSet.image _
      apply Set.Finite.subset hN
      intro p ⟨hp_neg, hp_nmem⟩
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe] at hp_nmem ⊢
      push Not at hp_nmem
      have hp_N := hp_nmem.2 hp_neg
      have h : -p - 1 ≥ 0 := by linarith
      use (-p - 1).toNat
      exact ⟨hp_N, by simp only [Int.toNat_of_nonneg h]; ring⟩)
