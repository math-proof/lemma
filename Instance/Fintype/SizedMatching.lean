module
public import Structure.v1.Atlas.AnAlgorithmistsToolkit.code.Matchings.Part3
@[expose] public section


namespace Matchings.PartialMatching

section

variable {n : ℕ} {G : BipartiteGraph n} (M : PartialMatching G)

noncomputable instance sizedMatchingFintype {n : ℕ} {G : BipartiteGraph n} {k : ℕ} :
    Fintype (SizedMatching G k) :=
  Fintype.ofInjective SizedMatching.edges (by
    intro a b h; cases a; cases b; simp only [SizedMatching.mk.injEq] at h ⊢; exact h)

end

end Matchings.PartialMatching
