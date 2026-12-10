/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/NumberTheory/NicolNumber.lean -/
module

public import Def.NumberTheory.NicolNumber
public import Lemma.Nat.NicolNumber
open MetaMathlibExt
open scoped BigOperators

public section

example : IsNicolNumber 1 :=
  Nat.NicolNumber test_t_nicol_two_one

