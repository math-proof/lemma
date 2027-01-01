module
public import Def.MetaMathlibExt.Nat.FunctionFinS
@[expose] public section


namespace MetaMathlibExt

/-- The type-3 `b`-nomial number: the number of length-`n` `b`-ary strings with exactly
`k` indispensable digits. The source convention at `n = 0` follows automatically: the
value is one at `k = 0` and zero otherwise. -/
def bNomialNumberType3 (b : ℕ) (_hb : 2 ≤ b) (n : ℕ) (k : ℤ) : ℕ :=
  Fintype.card { x : Fin n → Fin b // (bNomialIndispensableDigitCount x : ℤ) = k }

end MetaMathlibExt
