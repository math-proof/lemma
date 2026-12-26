module
public import Structure.v1.Atlas.AnAlgorithmistsToolkit.code.Matchings.Part3
@[expose] public section


namespace Matchings.PartialMatching

section

variable {n : ℕ} {G : BipartiteGraph n} (M : PartialMatching G)

instance sizedMatchingDecEq {n : ℕ} {G : BipartiteGraph n} {k : ℕ} :
    DecidableEq (SizedMatching G k) := by
  intro a b
  have h : a = b ↔ a.edges = b.edges := by
    constructor
    · intro h; subst h; rfl
    · intro h; cases a; cases b; simp only [SizedMatching.mk.injEq] at h ⊢; exact h
  rw [h]; exact inferInstance

end

end Matchings.PartialMatching
