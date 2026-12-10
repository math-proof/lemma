module
public import Def.Combinatorics.Matroid.Algebraic.Part2
public import Lemma.Finset.Matroid.Algebraic
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.Algebra.Field.ZMod
public import Def.MathlibExtTest.Combinatorics.Matroid.Algebraic.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/Combinatorics/Matroid/Algebraic.lean -/
namespace AlgebraicMatroidTest

example : Matroid.IsAlgebraicOver ℚ testMatroid :=
  Finset.Matroid.Algebraic.toIsAlgebraicOver (self := repId)

example : Matroid.IsAlgebraic testMatroid :=
  Finset.Matroid.Algebraic (self := repSomeId)

example : testMatroid =
    (AlgebraicIndependent.matroid ℚ ℚ).comapOn testMatroid.E repId.realize :=
  repId.matroid_eq

end AlgebraicMatroidTest
