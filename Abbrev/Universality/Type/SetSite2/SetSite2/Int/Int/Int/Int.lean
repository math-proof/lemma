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
public import Instance.Fintype.LeftSide
public import Instance.Fintype.RightSide
public import Abbrev.Universality.Type.Int.Int.Int.Int
@[expose] public section


namespace StatMech.Universality

open StatMech.Lattice in
abbrev RlcRestrictedCrossingPath (a b c d : ℤ) (L R : Set (Site 2)) :=
  {gamma : RlcCrossingPath a b c d //
    (gamma.1 : Site 2) ∈ L ∧ (gamma.2.1 : Site 2) ∈ R}

end StatMech.Universality
