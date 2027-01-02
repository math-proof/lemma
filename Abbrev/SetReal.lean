module
public import Abbrev.SetReal.Nat
@[expose] public section


abbrev CantorSet : Set ℝ := ⋂ n : ℕ, CantorInterval n
