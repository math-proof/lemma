module
public import Def.v1.Atlas.AlgebraicGeometryI.code.SmoothnessJacobianCriterion.Part2
@[expose] public section


/-- The image of the point ideal in the quotient is maximal. -/
instance maxIdealInQuotient_SJC_isMaximal {k : Type*} [Field k] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) k))
    (x : Fin n → k) (hI : I ≤ maxIdealOfPoint_SJC x) :
    (maxIdealInQuotient_SJC I x hI).IsMaximal := by
  apply Ideal.IsMaximal.map_of_surjective_of_ker_le
  · exact Ideal.Quotient.mk_surjective
  · rwa [Ideal.mk_ker]
