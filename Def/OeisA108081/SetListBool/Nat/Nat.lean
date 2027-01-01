module
public import Mathlib
@[expose] public section


namespace OeisA108081

def WeightBits (N K : ℕ) : Set (List Bool) :=
  {b | b.length = N ∧ b.count true = K}

end OeisA108081
