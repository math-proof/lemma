module
public import Def.PermFin.Word.Fin
@[expose] public section


namespace Equiv.Perm

/-- **Proposition prop.perm.redword-lehmer**: The canonical reduced word for σ.
For each i, define a_i = cyc_{i', i'-1, ..., i} = s_{i'-1} s_{i'-2} ... s_i
where i' = i + ℓ_i(σ). Then σ = a_1 a_2 ... a_n.

This gives an explicit algorithm to construct a reduced word from the Lehmer code.
The word is constructed by concatenating the Lehmer blocks for each position i = 0, 1, ..., n-1. -/
def canonicalReducedWord {n : ℕ} (σ : Perm (Fin n)) : Word n :=
  ((List.finRange n).map (lehmerBlock σ)).flatten

end Equiv.Perm
