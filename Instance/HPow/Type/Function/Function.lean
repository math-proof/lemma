module
@[expose] public section


/-- Raise a fixed base to the exponent at each index of an endofunction. -/
instance Function.instHPowEndo {α : Type u} {β : Type v} [HPow α β α] :
    HPow α (β → β) (β → α) where
  hPow x f i := x ^ f i
