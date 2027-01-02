module
public import Structure.TestFunctions.SchwartzTestFunctionSpace.FunctionEuclideanSpaceRealFin_Complex.Any_All_EqToFunS
public import Structure.SchwartzWeightedSobolev.MemAllWeightedSobolev.FunctionEuclideanSpaceRealFin_Complex.WeightedSobolevSpace.All_EqToFunS
@[expose] public section


namespace SchwartzWeightedSobolev

/-- A function `f : ℝⁿ → ℂ` is Schwartz if it arises as the underlying
function of some element of `SchwartzTestFunctionSpace n`. -/
@[simp]

def IsSchwartz (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ∃ u : TestFunctions.SchwartzTestFunctionSpace n, u.toFun = f

end SchwartzWeightedSobolev

/-- A function `f : ℝⁿ → ℂ` lies in every weighted Sobolev space if it arises
as the underlying function of some `MemAllWeightedSobolev n`. -/
def SchwartzWeightedSobolev.IsInAllWeightedSobolev (n : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ∃ w : MemAllWeightedSobolev n, w.toFun = f
