module
public import Theorem.StatisticalMechanics.Code.RSW.Defs.Part2
@[expose] public section


namespace StatMech.Universality

open StatMech.Lattice in
open StatMech.RSW.Box in
abbrev RlcCrossingPath (a b c d : ℤ) :=
  Σ x : leftSide a b c d, Σ y : rightSide a b c d,
    ((hypercubicLattice 2).induce (rect a b c d)).Path
      ⟨(x : Site 2), leftSide_subset x.2⟩
      ⟨(y : Site 2), rightSide_subset y.2⟩

end StatMech.Universality
