module
public import Def.LinearAlgebra.Matrix.Determinant.CauchyBinet.Part4
public import Def.CauchyBinet.Prop.Nat.PermFin
@[expose] public section


namespace AlgebraicCombinatorics.CauchyBinet

/-- Restriction of a permutation to {i | i.val < k} using Mathlib's `subtypePerm`. -/
noncomputable def restrictToLt {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (hσ : preservesPrefix σ k) : Equiv.Perm {i : Fin n // ltPred n k i} :=
  σ.subtypePerm fun i => by
    simp only [ltPred]
    exact (hσ i).symm

/-- Restriction of a permutation to {i | i.val ≥ k} using Mathlib's `subtypePerm`. -/
noncomputable def restrictToGe {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (hσ : preservesPrefix σ k) : Equiv.Perm {i : Fin n // ¬ltPred n k i} :=
  σ.subtypePerm fun i => by
    simp only [ltPred, not_lt]
    constructor
    · intro h
      exact Nat.le_of_not_lt fun hc => Nat.not_lt.mpr h ((hσ i).mp hc)
    · intro h
      exact Nat.le_of_not_lt fun hc => Nat.not_lt.mpr h ((hσ i).mpr hc)

end AlgebraicCombinatorics.CauchyBinet
