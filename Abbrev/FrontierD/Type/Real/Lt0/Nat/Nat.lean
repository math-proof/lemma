module
public import Abbrev.StatisticalMechanics.Code.FrontierD.SixVertexFiniteTorus
@[expose] public section


namespace StatMech.FrontierD

abbrev SixVertexPeriodicRows (N M : ℕ) (hM : 0 < M) (c : ℝ) :=
  MatrixCompatibleCycle hM (sixVertexTransfer N c)

end StatMech.FrontierD
