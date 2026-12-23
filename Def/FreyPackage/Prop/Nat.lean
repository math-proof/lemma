module
public import Structure.FLTPrelim_FreyPackage
@[expose] public section


namespace FreyPackage

def ExchangeCongruence (P : FreyPackage) (q : ℕ) : Prop :=
  (P.p : ℤ) ∣ (q : ℤ) ^ 2 - 1

end FreyPackage
