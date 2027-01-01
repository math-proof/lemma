module
public import Def.Combinatorics.Young.LittlewoodRichardson.Part9
@[expose] public section


namespace AlgebraicCombinatorics

/-- Count of free k's in row i restricted to columns < j.
    This is an alias for `freeKCountBefore` for use in the prefix-matching context. -/
noncomputable abbrev freeKCountPrefix {N : ℕ} {lam mu : Fin N → ℕ} (T : Tableau lam mu) (i : Fin N)
    (k : Fin N) (hk : k.val + 1 < N) (j : ℕ) : ℕ :=
  freeKCountBefore T i k hk j

end AlgebraicCombinatorics
