module
@[expose] public section


/-- Constant `Fin 3` family with identity maps: diagonal tuples are limits. -/
def InverseLimitTest.finId : ∀ ⦃i j : Fin 2⦄, i ≤ j → Fin 3 → Fin 3 := fun {_ _} _ => id
