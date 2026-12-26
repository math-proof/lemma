module
public import Instance.IsMaximalMaxIdealInQuotient_SJCI
@[expose] public section


/-- The image of the point ideal in the quotient is prime (follows from maximal). -/
instance maxIdealInQuotient_SJC_isPrime {k : Type*} [Field k] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) k))
    (x : Fin n → k) (hI : I ≤ maxIdealOfPoint_SJC x) :
    (maxIdealInQuotient_SJC I x hI).IsPrime :=
  (maxIdealInQuotient_SJC_isMaximal I x hI).isPrime
