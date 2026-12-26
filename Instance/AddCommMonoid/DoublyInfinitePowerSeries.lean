module
public import Def.RingTheory.LaurentSeries.Part5
@[expose] public section


namespace AlgebraicCombinatorics.DoublyInfinitePowerSeries

section

variable {K : Type*} [Semiring K]

instance : AddCommMonoid (DoublyInfinitePowerSeries K) := Pi.addCommMonoid

end

end AlgebraicCombinatorics.DoublyInfinitePowerSeries
