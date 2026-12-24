import Initialize.Tactic.Attr.Basic


/--
[Ideal_exists_mem_forall_not_mem_of_forall_not_le](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_Ideal_exists_mem_forall_not_mem_of_forall_not_le.lean)
-/
@[path]
private lemma main
  [CommRing R]
  {J : Ideal R}
  {S : Finset (Ideal R)}
-- given
  (h₀ : ∀ P ∈ S, P.IsPrime)
  (h : ∀ P ∈ S, ¬ J ≤ P) :
-- imply
  ∃ i ∈ J, ∀ P ∈ S, i ∉ P := by
-- proof
  classical
  by_contra hcon
  push Not at hcon
  have hsub : ((J : Set R) ⊆ ⋃ P ∈ (↑S : Set (Ideal R)), ((id P : Ideal R) : Set R)) := by
    intro x hx
    obtain ⟨P, hP, hxP⟩ := hcon x hx
    exact Set.mem_biUnion hP hxP
  obtain hS0 | ⟨P₀, hP₀⟩ := S.eq_empty_or_nonempty
  ·
    obtain ⟨P, hP, -⟩ := hcon 0 J.zero_mem
    rw [hS0] at hP; exact absurd hP (Finset.notMem_empty P)
  · obtain ⟨P, hP, hle⟩ := (Ideal.subset_union_prime P₀ P₀ (fun P hP _ _ => h₀ P hP)).mp hsub
    exact h P hP hle


-- created on 2026-10-05
-- updated on 2026-12-23
