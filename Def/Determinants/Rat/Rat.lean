module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics.Determinants

/-- Explicit polynomial formula for genDenom 2 offset -/
def genDenomPoly2 (x : ℚ) : ℚ := x * (x + 1)^2 * (x + 2)

/-- Explicit polynomial formula for genDenom 3 offset -/
def genDenomPoly3 (x : ℚ) : ℚ := x * (x + 1)^2 * (x + 2)^3 * (x + 3)^2 * (x + 4)

/-- Explicit polynomial formula for genDenom 4 offset -/
def genDenomPoly4 (x : ℚ) : ℚ := x * (x + 1)^2 * (x + 2)^3 * (x + 3)^4 * (x + 4)^3 * (x + 5)^2 * (x + 6)

/-- Explicit polynomial formula for genDenom 5 offset -/
def genDenomPoly5 (x : ℚ) : ℚ := 
  x * (x + 1)^2 * (x + 2)^3 * (x + 3)^4 * (x + 4)^5 * (x + 5)^4 * (x + 6)^3 * (x + 7)^2 * (x + 8)

/-- Explicit polynomial formula for genDenom 6 offset -/
def genDenomPoly6 (x : ℚ) : ℚ := 
  x * (x + 1)^2 * (x + 2)^3 * (x + 3)^4 * (x + 4)^5 * (x + 5)^6 * (x + 6)^5 * (x + 7)^4 * (x + 8)^3 * (x + 9)^2 * (x + 10)

/-- Explicit polynomial formula for genDenom 7 offset -/
def genDenomPoly7 (x : ℚ) : ℚ := 
  x * (x + 1)^2 * (x + 2)^3 * (x + 3)^4 * (x + 4)^5 * (x + 5)^6 * (x + 6)^7 * 
  (x + 7)^6 * (x + 8)^5 * (x + 9)^4 * (x + 10)^3 * (x + 11)^2 * (x + 12)

/-- Explicit polynomial formula for genDenom 8 offset -/
def genDenomPoly8 (x : ℚ) : ℚ := 
  x * (x + 1)^2 * (x + 2)^3 * (x + 3)^4 * (x + 4)^5 * (x + 5)^6 * (x + 6)^7 * (x + 7)^8 *
  (x + 8)^7 * (x + 9)^6 * (x + 10)^5 * (x + 11)^4 * (x + 12)^3 * (x + 13)^2 * (x + 14)

end AlgebraicCombinatorics.Determinants
