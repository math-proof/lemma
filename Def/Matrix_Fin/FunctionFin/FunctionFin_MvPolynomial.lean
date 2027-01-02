module
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Localization.AtPrime.Basic
@[expose] public section


/-- The Jacobian matrix of `f_1, ..., f_m ∈ k[X_1, ..., X_n]` at the point `x ∈ k^n`. -/
noncomputable def jacobianMatrix_P31 {k : Type*} [Field k] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) k) (x : Fin n → k) :
    Matrix (Fin m) (Fin n) k :=
  fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (f i))
