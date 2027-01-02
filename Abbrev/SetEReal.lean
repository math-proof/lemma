module
public import Mathlib
@[expose] public section


/-- Example 6.2.7 -/
abbrev Example_6_2_7 : Set EReal := { x | ∃ n:ℕ, x = -((n+1):EReal)} ∪ {⊥}

abbrev Example_6_2_8 : Set EReal := { x | ∃ n:ℕ, x = (1 - (10:ℝ)^(-(n:ℤ)-1):Real)}

abbrev Example_6_2_9 : Set EReal := { x | ∃ n:ℕ, x = n+1}
