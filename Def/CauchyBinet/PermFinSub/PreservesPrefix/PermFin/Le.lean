module
public import Def.CauchyBinet.SimeqFin_Brace.Le.Nat.Nat
@[expose] public section


namespace AlgebraicCombinatorics.CauchyBinet

/-- Convert restrictToGe to a permutation on Fin (n-k) using finEquivSubtypeGe. -/
noncomputable def restrictToGeAsFinNK {n k : ℕ} (hk : k ≤ n) (σ : Equiv.Perm (Fin n)) 
    (hσ : preservesPrefix σ k) : Equiv.Perm (Fin (n - k)) :=
  (finEquivSubtypeGe n k hk).symm.permCongr (restrictToGe σ k hσ)

end AlgebraicCombinatorics.CauchyBinet
