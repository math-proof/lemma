module
public import Def.v1.Atlas.AlgebraicGeometryI.code.Prop31SmoothLocalGenerators.Part2
@[expose] public section


/-- The image maximal ideal in the quotient is maximal. -/
instance maxIdealInQuotient_P31_isMaximal {k : Type*} [Field k] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) k))
    (x : Fin n → k) (hI : I ≤ maxIdealOfPoint_P31 x) :
    (maxIdealInQuotient_P31 I x hI).IsMaximal := by
  apply Ideal.IsMaximal.map_of_surjective_of_ker_le
  · exact Ideal.Quotient.mk_surjective
  · rwa [Ideal.mk_ker]
