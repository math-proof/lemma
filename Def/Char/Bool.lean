module
@[expose] public section


/--
check whether the char is within range ₀₁₂₃₄₅₆₇₈₉
-/
def Char.isSubscriptDigit (c : Char) : Bool :=
  c ≥ '₀' && c ≤ '₉'
