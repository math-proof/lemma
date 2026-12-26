module
public import Instance.IsMaximalMaxIdealInQuotient_P31I
@[expose] public section


/-- The image maximal ideal in the quotient is prime. -/
instance maxIdealInQuotient_P31_isPrime {k : Type*} [Field k] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) k))
    (x : Fin n → k) (hI : I ≤ maxIdealOfPoint_P31 x) :
    (maxIdealInQuotient_P31 I x hI).IsPrime :=
  (maxIdealInQuotient_P31_isMaximal I x hI).isPrime
