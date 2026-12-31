module
public import Abbrev.StatisticalMechanics.Code.Universality.IsingFermionicSquareWiredRibbon
public import Abbrev.StatisticalMechanics.Code.Universality.IsingFermionicSquareWiredPortGeometry
@[expose] public section


namespace StatMech.Universality

abbrev FKIsingSquareWiredPhysicalBlackCarrier (n : Nat) :=
  {x : FKIsingSquareWiredBlackCarrier n //
    x.1 ≠ (.terminal : FKIsingSquareWiredCarrier n)}

abbrev FKIsingSquareWiredExpandedCarrier (n : Nat) :=
  FKIsingSquareWiredSlotCarrier n ⊕ Fin (2 * n)

end StatMech.Universality
