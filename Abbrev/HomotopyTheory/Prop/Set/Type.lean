module
public import Mathlib.Topology.Homotopy.Contractible
@[expose] public section


namespace HomotopyTheory

/-- **Definition 5.12** (Star-shaped). A subset `s ⊆ E` is star-shaped with respect to
`b ∈ s` if for every `x ∈ s` the segment `{tb + (1-t)x : t ∈ [0,1]}` lies in `s`.
Realized as Mathlib's `StarConvex ℝ b s`. -/
abbrev IsStarShaped {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (b : E) (s : Set E) : Prop :=
  StarConvex ℝ b s

end HomotopyTheory
