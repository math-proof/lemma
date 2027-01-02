module
public import Instance.Zero.CauchySequence
public import Abbrev.Chapter5.Type
@[expose] public section


namespace Chapter5

open Classical in
/--
  It is convenient in Lean to assign the "dummy" value of {lean}`0` to {lean}`LIM a` when {lean}`a` is not Cauchy.
  This requires classical logic, because the property of being Cauchy is not computable or
  decidable.
-/
noncomputable abbrev LIM (a:ℕ → ℚ) : Real :=
  Quotient.mk _ (if h : (Sequence.ofNatFun a).IsCauchy then CauchySequence.mk' h else (0:CauchySequence))

end Chapter5
