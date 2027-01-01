module
public import Instance.NumberTheory.BNomialNumberType3
@[expose] public section


namespace MetaMathlibExt

/-- The number `ι(x)` of indispensable digits in a finite `b`-ary string. -/
def bNomialIndispensableDigitCount {n b : ℕ} (x : Fin n → Fin b) : ℕ :=
  Fintype.card { p : Fin n // IsBNomialIndispensableDigit x p }

end MetaMathlibExt
