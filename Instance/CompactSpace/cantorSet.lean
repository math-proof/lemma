module
public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
@[expose] public section


namespace FunctionalAnalysis.GeometricWanted

instance instCompactSpaceCantor : CompactSpace (cantorSet) :=
  isCompact_iff_compactSpace.mp isCompact_cantorSet

end FunctionalAnalysis.GeometricWanted
