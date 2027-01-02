module
public import Abbrev.StatisticalMechanics.Code.Exact3D.FiniteDimensionalRG
@[expose] public section


namespace StatMech.Exact3D.FiniteHyperbolicSplitting

abbrev hamiltonian {n : ℕ} (_H : FiniteHyperbolicSplitting n) :
    EffectiveHamiltonian where
  carrier := State n

end StatMech.Exact3D.FiniteHyperbolicSplitting
