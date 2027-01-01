module
public import Mathlib
@[expose] public section


namespace Green25

def scale25 (t : ℕ) : ℕ := 2 ^ (4 * (2 ^ t) ^ 2)

def level25 (N : ℕ) : ℕ := Nat.log 4 (Nat.log 2 N) - 1

end Green25
