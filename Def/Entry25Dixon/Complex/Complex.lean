module
public import Mathlib.Analysis.Complex.Exponential
public import Def.Analysis.SpecialFunctions.Part1Ch9Entry25Dixon.Part3
@[expose] public section


namespace Ramanujan.Part1Ch9.Entry25Dixon

noncomputable def dixonV (u : ℂ) : ℂ := u / (u - 1)

noncomputable def dixonF (u : ℂ) : ℂ :=
  dixonLi u + dixonLi (dixonV u)
    + (1 / 2 : ℂ) * (Complex.log (1 - u) * Complex.log (1 - u))

end Ramanujan.Part1Ch9.Entry25Dixon
