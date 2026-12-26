module
public import Instance.AddCommMonoid.DoublyInfinitePowerSeries
@[expose] public section


namespace AlgebraicCombinatorics.DoublyInfinitePowerSeries

section

variable {K : Type*} [Semiring K]

instance : Module K (DoublyInfinitePowerSeries K) := Pi.module _ _ _

end

end AlgebraicCombinatorics.DoublyInfinitePowerSeries
