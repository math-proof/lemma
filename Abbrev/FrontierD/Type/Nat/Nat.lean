module
public import Abbrev.StatisticalMechanics.Code.FrontierD.SixVertexRectangleGluing
@[expose] public section


namespace StatMech.FrontierD

abbrev SixVertexRectangleBalancedBoundaryFibers (N M : ℕ) :=
  Σ ξ : {ξ : SixVertexToroidalBoundary N M // ξ.Balanced},
    SixVertexRectangleBoundaryFiber
      (sixVertexToroidalRectangleBoundary ξ.1)

end StatMech.FrontierD
