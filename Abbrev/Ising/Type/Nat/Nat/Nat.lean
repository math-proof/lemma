module
public import Structure.StatisticalMechanics.Code.FrontierA.IsingRectangularDobrushin
@[expose] public section


namespace StatMech.Ising

abbrev RectangularPrismInteraction (m n h : Nat) :=
  (Fin (m - 1) × Fin n × Fin (2 * h + 1)) ⊕
    ((Fin m × Fin (n - 1) × Fin (2 * h + 1)) ⊕
      ((Fin m × Fin n × Fin (2 * h)) ⊕ RectangularPrismSite m n h))

end StatMech.Ising
