module
public import Mathlib.NumberTheory.LegendreSymbol.Basic
@[expose] public section


namespace MetaMathlibExt

abbrev r3legTwoSq (p : ℕ) (c : ZMod p) :=
  {z : ZMod p × ZMod p // z.1 ^ 2 + z.2 ^ 2 = c}

abbrev r3legSqrtPairs (p : ℕ) (Δ : ZMod p) :=
  {z : ZMod p × ZMod p // z.1 ^ 2 = Δ * z.2 ^ 2}

abbrev r3legSqrts (p : ℕ) (Δ : ZMod p) :=
  {z : ZMod p // z ^ 2 = Δ}

end MetaMathlibExt
