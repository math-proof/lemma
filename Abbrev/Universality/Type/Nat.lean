module
public import Abbrev.StatisticalMechanics.Code.Universality.IsingFermionicSquareWiredRibbon
@[expose] public section


namespace StatMech.Universality

abbrev FKIsingSquareWiredPhysicalBlackCarrier (n : Nat) :=
  {x : FKIsingSquareWiredBlackCarrier n //
    x.1 ≠ (.terminal : FKIsingSquareWiredCarrier n)}

end StatMech.Universality
