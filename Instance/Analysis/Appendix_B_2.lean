module

public import Mathlib
public import Theorem.Analysis.Appendix_B_1.Part8
public import Abbrev.PosintDecimal.Nat.Nat.PosintDecimal
public import Def.Analysis.Appendix_B_2
/-!
# Analysis I, Appendix B.2: The decimal representation of real numbers

An implementation of the decimal representation of Mathlib's real numbers {lean}`ℝ`.

This is separate from the way decimal numerals are already represented in Mathlib.  We also represent the integer part of the natural numbers just by {lean}`ℕ`, avoiding using the decimal representation from the
previous section, although we still retain the {name}`AppendixB.Digit` class.
-/
@[expose] public section

namespace AppendixB

open NNReal NNRealDecimal

noncomputable instance NNRealDecimal.instCoeNNReal : Coe NNRealDecimal NNReal where
  coe := toNNReal

end AppendixB
