module
public import Mathlib
@[expose] public section


namespace OeisA108081

noncomputable def geomStepPolynomial (m : ℕ) : Polynomial ℕ :=
  ∑ i ∈ Finset.range (m + 1),
    (Polynomial.X + Polynomial.X ^ 2) ^ i

open Nat in
noncomputable def fibPolynomial (m : ℕ) : Polynomial ℕ :=
  ∑ r ∈ Finset.range (m + 1),
    Polynomial.C (fib (r + 1)) * Polynomial.X ^ r

end OeisA108081
