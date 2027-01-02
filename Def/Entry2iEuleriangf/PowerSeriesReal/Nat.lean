module
public import Def.Analysis.SpecialFunctions.Part1Ch5Entry2iEuleriangf.Part6
@[expose] public section


namespace Ramanujan.Part1Ch5.Entry2iEuleriangf

noncomputable def psY (N : ℕ) : PowerSeries ℝ := Polynomial.aeval psW (psYpoly N)

noncomputable def psG (N : ℕ) : PowerSeries ℝ :=
  (psE - psEb) * psY N -
    PowerSeries.C (2 : ℝ) * PowerSeries.X

end Ramanujan.Part1Ch5.Entry2iEuleriangf
