module
public import Def.CauchyBinet.SimeqFin_Brace.Le.Nat.Nat
@[expose] public section


namespace AlgebraicCombinatorics.CauchyBinet

/-- Convert restrictToLt to a permutation on Fin k using finEquivSubtypeLt. -/
noncomputable def restrictToLtAsFink {n k : ℕ} (hk : k ≤ n) (σ : Equiv.Perm (Fin n)) 
    (hσ : preservesPrefix σ k) : Equiv.Perm (Fin k) :=
  (finEquivSubtypeLt n k hk).symm.permCongr (restrictToLt σ k hσ)

end AlgebraicCombinatorics.CauchyBinet
