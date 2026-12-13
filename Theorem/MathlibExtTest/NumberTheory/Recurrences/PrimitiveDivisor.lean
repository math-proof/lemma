/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/NumberTheory/Recurrences/PrimitiveDivisor.lean -/
module

public import Mathlib.Tactic
public import Def.NumberTheory.Recurrences.PrimitiveDivisor
public import Lemma.Nat.Recurrences.PrimitiveDivisor
public import Def.MathlibExtTest.NumberTheory.Recurrences.PrimitiveDivisor

public section

namespace LucasSequenceTest

open LucasSequence Nat

example : IsPrimitiveDivisor sampleSequence 5 3 7 := by
  norm_num [IsPrimitiveDivisor, sampleSequence]

example : ¬IsPrimitiveDivisor sampleSequence 7 3 7 := by
  intro h
  exact Nat.Recurrences.PrimitiveDivisor.not_dvd_discriminant h (by norm_num)

example : IsPrimitiveDivisor firstTermSequence 5 1 7 := by
  norm_num [IsPrimitiveDivisor, firstTermSequence]

example : ¬IsPrimitiveDivisor zeroAtZero 5 0 7 := by
  norm_num [IsPrimitiveDivisor]

example (h : IsPrimitiveDivisor sampleSequence 5 3 7) : Nat.Prime 7 :=
  Nat.Recurrences.PrimitiveDivisor.prime h

example (h : IsPrimitiveDivisor sampleSequence 5 3 7) : 0 < 3 :=
  Nat.Recurrences.PrimitiveDivisor h

example (h : IsPrimitiveDivisor sampleSequence 5 3 7) : (7 : ℤ) ∣ sampleSequence 3 :=
  Nat.Recurrences.PrimitiveDivisor.dvd_term h

example (h : IsPrimitiveDivisor sampleSequence 5 3 7) :
  ¬(7 : ℤ) ∣ 5 * ∏ k ∈ Finset.Ico 1 3, sampleSequence k :=
  Nat.Recurrences.PrimitiveDivisor.not_dvd_badPart h

example (h : IsPrimitiveDivisor sampleSequence 5 3 7) : ¬(7 : ℤ) ∣ sampleSequence 2 :=
  Nat.Recurrences.PrimitiveDivisor.not_dvd_prior h (by decide)

end LucasSequenceTest
