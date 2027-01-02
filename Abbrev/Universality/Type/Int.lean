module
public import Theorem.StatisticalMechanics.Code.Percolation.Exploration.Part5
public import Theorem.StatisticalMechanics.Code.Percolation.OffClusterIndep.Part4
public import Theorem.StatisticalMechanics.Code.Percolation.SurfaceReassembly
public import Theorem.StatisticalMechanics.Code.RSW.Defs.Part7
public import Theorem.StatisticalMechanics.Code.Inequalities.Harris
public import Theorem.StatisticalMechanics.Code.Lattice.JordanExteriorClosure.Part8
public import Theorem.StatisticalMechanics.Code.Lattice.ClosedContourSeparation.Part2
public import Theorem.StatisticalMechanics.Code.Lattice.StraightWalk.Part4
public import Theorem.StatisticalMechanics.Code.Universality.CrossingTranslationInvariance.Part3
public import Theorem.StatisticalMechanics.Code.Universality.ConnectedRCoastClose.Part13
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Theorem.StatisticalMechanics.Code.Universality.RSWLowestCrossing.Part19
@[expose] public section


namespace StatMech.Universality

abbrev RlcRightDiagonalPath (n : ℤ) :=
  RlcRestrictedCrossingPath 0 (2 * n) (-n) n rlc_lowerHalf rlc_upperHalf

abbrev RlcLeftDiagonalPath (n : ℤ) :=
  RlcRestrictedCrossingPath (-2 * n) 0 (-n) n rlc_lowerHalf rlc_upperHalf

abbrev RlcDiagonalPathPair (n : ℤ) :=
  RlcRightDiagonalPath n × RlcLeftDiagonalPath n

end StatMech.Universality
