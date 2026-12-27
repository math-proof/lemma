module
public import Mathlib
public import Theorem.Analysis.Misc.Probability.Part2
public import Class.ProbabilityTheory.FinitelyAdditive.ExampleProb.Type.BooleanAlgebra.FinitelyAdditive
public section


/-! Some finite probability theory -/


namespace ProbabilityTheory

namespace FinitelyAdditive

variable {A:Type*} [BooleanAlgebra A] (P: FinitelyAdditive A)
         {A':Type*} [BooleanAlgebra A'] (P': FinitelyAdditive A')

-- an example of how a probability space can be extended while preserving various properties

end FinitelyAdditive
end ProbabilityTheory
