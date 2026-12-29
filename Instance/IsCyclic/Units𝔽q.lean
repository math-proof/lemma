module
public import Theorem.v1.Atlas.EllipticCurves.code.FiniteFields.Part3
@[expose] public section


/-- Specialization of Corollary 3.13 to `𝔽q p n`: the multiplicative group
`(𝔽q p n)ˣ` is cyclic. -/
noncomputable instance 𝔽q_units_isCyclic (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsCyclic (𝔽q p n)ˣ := by
  haveI : Fintype (𝔽q p n) := Fintype.ofFinite _
  exact finite_field_mult_isCyclic (𝔽q p n)
