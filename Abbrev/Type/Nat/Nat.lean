module
public import Mathlib.FieldTheory.Finite.GaloisField
@[expose] public section


/-- Notation `𝔽q p n` for the finite field with `p^n` elements, defined
as `GaloisField p n` (the splitting field of `X^(p^n) - X` over `𝔽_p`).
Matches Definition 3.4. -/
abbrev 𝔽q (p : ℕ) [Fact p.Prime] (n : ℕ) := GaloisField p n
