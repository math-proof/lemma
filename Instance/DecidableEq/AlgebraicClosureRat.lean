module
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
@[expose] public section


noncomputable instance instDecEqAlgebraicClosureRat :
    DecidableEq (AlgebraicClosure ℚ) :=
  Classical.decEq _
