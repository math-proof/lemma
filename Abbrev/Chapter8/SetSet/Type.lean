module
public import Mathlib
@[expose] public section


namespace Chapter8

/-- Exercise 8.5.6 -/
abbrev OrderIdeals (X: Type) [PartialOrder X] : Set (Set X) := .Iic '' (.univ : Set X)

end Chapter8
