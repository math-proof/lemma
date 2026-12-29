module
public import Mathlib.RepresentationTheory.FinGroupCharZero
public import Mathlib.Analysis.Complex.Polynomial.Basic
@[expose] public section


namespace BurnsidePaqb

section

variable (G : Type) [Group G] [Fintype G]

/-- The trivial representation is irreducible: submodules of `ℂ` are `⊥`/`⊤`. -/
instance trivial_isIrreducible : (Representation.trivial ℂ G ℂ).IsIrreducible :=
  @IsSimpleOrder.of_forall_eq_top _ _ _
    ⟨⊤, ⊥, fun h => by
      have htop : (⊤ : Subrepresentation (Representation.trivial ℂ G ℂ)).toSubmodule
          = ⊤ := rfl
      have hbot : (⊥ : Subrepresentation (Representation.trivial ℂ G ℂ)).toSubmodule
          = ⊥ := rfl
      have hsub : (⊤ : Submodule ℂ ℂ) = ⊥ := by rw [← htop, ← hbot, h]
      have h1 : (1 : ℂ) ∈ (⊤ : Submodule ℂ ℂ) := Submodule.mem_top
      rw [hsub] at h1
      simp at h1⟩
    fun U hU => by
      rcases eq_bot_or_eq_top U.toSubmodule with h | h
      · exfalso
        apply hU
        have hU' : U.toSubmodule
            = (⊥ : Subrepresentation (Representation.trivial ℂ G ℂ)).toSubmodule := by
          rw [h]; rfl
        exact Subrepresentation.toSubmodule_injective hU'
      · have hU' : U.toSubmodule
            = (⊤ : Subrepresentation (Representation.trivial ℂ G ℂ)).toSubmodule := by
          rw [h]; rfl
        exact Subrepresentation.toSubmodule_injective hU'

end

end BurnsidePaqb
