module
public import Def.MathlibExtTest.NumberTheory.Cyclotomic.CubicResidueSymbol.Part2
public import Instance.IsPrincipalIdealRing.RingOfIntegersCyclotomicField3Rat
@[expose] public section


noncomputable def MetaMathlibExtTest.concretePrime :
    NumberField.RingOfIntegers (CyclotomicField 3 ℚ) :=
  Submodule.IsPrincipal.generator MetaMathlibExtTest.concretePrimeIdeal
