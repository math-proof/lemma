/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.
-/

module
public import Mathlib
public import Def.Combinatorics.Enumerative.WeightedSets
@[expose] public section
open PowerSeries Finset BigOperators


namespace WeightedSet

variable {R : Type*} [CommSemiring R]
section
variable {α β γ : Type*}
/-- An isomorphism between weighted sets is a weight-preserving bijection.
    (Definition \ref{def.gf-ws.weighted-sets}(d)) -/
structure Isomorphism (W₁ : WeightedSet α) (W₂ : WeightedSet β) where
  /-- The underlying bijection -/
  toEquiv : α ≃ β
  /-- The bijection preserves weights -/
  weight_eq : ∀ a : α, W₂.weight (toEquiv a) = W₁.weight a
end

end WeightedSet
