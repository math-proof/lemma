module
public import Theorem.RingTheory.HahnSeries.LaurentSeries.Part3
@[expose] public section


/-- Type equivalence between the two balanced ternary representations.
This shows the types `BalancedTernaryRep n` and `AlgebraicCombinatorics.BalancedTernaryRepresentation n`
are equivalent (bijective correspondence). -/
noncomputable def AlgebraicCombinatorics.FPS.Laurent.balancedTernary_equiv (n : ℤ) :
    BalancedTernaryRep n ≃ BTRep n where
  toFun := BalancedTernaryRep.toInductive
  invFun := BTRep.toFinsupp
  left_inv r := by
    have h := r.toInductive_toFinsupp_digits
    cases r with | mk digits _ _ =>
    simp only [BTRep.toFinsupp, BalancedTernaryRep.toInductive] at h ⊢
    congr 1
  right_inv r := by
    have h := r.toFinsupp_toInductive_digits
    cases r with | mk digits _ _ =>
    simp only [BalancedTernaryRep.toInductive, BTRep.toFinsupp] at h ⊢
    congr 1
