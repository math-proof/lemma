module
public import Theorem.Combinatorics.Enumerative.InclusionExclusion1.Part2
@[expose] public section


/-- The `Derangement` type is equivalent to the subtype of `derangements α`.
This establishes that our explicit type is equivalent to Mathlib's set-based definition. -/
def AlgebraicCombinatorics.InclusionExclusion.Derangement.equivDerangements (α : Type*) :
    Derangement α ≃ (derangements α : Set (Equiv.Perm α)) :=
  { toFun := fun σ => ⟨σ.val, σ.mem_derangements⟩
    invFun := fun σ => ⟨σ.val, σ.prop⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
