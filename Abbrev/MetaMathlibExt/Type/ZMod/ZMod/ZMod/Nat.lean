module
public import Mathlib.NumberTheory.LegendreSymbol.Basic
@[expose] public section


namespace MetaMathlibExt

abbrev r3legBinaryZeros (p : ℕ) (a b d : ZMod p) :=
  {z : ZMod p × ZMod p // a * z.1 ^ 2 + 2 * b * z.1 * z.2 + d * z.2 ^ 2 = 0}

end MetaMathlibExt
