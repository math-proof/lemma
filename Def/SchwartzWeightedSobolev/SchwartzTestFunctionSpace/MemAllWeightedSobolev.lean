module
public import Def.SchwartzWeightedSobolev.Brace.MemAllWeightedSobolev
@[expose] public section


namespace SchwartzWeightedSobolev

/-- Plain version of `allWeightedSobolevToSchwartz` discarding the proof of
the pointwise identity. -/
def allWeightedSobolevToSchwartz' {n : ℕ}
    (w : MemAllWeightedSobolev n) :
    TestFunctions.SchwartzTestFunctionSpace n :=
  (allWeightedSobolevToSchwartz w).val

end SchwartzWeightedSobolev
