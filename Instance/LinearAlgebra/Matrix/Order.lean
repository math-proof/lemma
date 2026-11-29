module
public import Mathlib.Data.Matrix.Basic


@[expose] public section

namespace Matrix

variable {m n : Type*} {α : Type*}

/-- Pointwise `≤` on matrices: `A ≤ B` iff every entry of `A` is `≤` the corresponding entry of `B`. -/
instance instLE [LE α] : LE (Matrix m n α) where
  le A B := ∀ i j, A i j ≤ B i j

/-- Pointwise `<` on matrices: every entry of `A` is `<` the corresponding entry of `B`.
Low priority so that, when `α` is a partial order, the strict order induced by the
pointwise partial order (see `instPartialOrderPointwise`) is used instead. -/
instance (priority := low) instLT [LT α] : LT (Matrix m n α) where
  lt A B := ∀ i j, A i j < B i j

/-- Pointwise partial order on matrices. Its strict relation is the one induced by `≤`
(`A < B ↔ A ≤ B ∧ ¬ B ≤ A`), not entrywise strict inequality. -/
instance instPartialOrderPointwise [PartialOrder α] : PartialOrder (Matrix m n α) where
  le A B := ∀ i j, A i j ≤ B i j
  lt A B := (∀ i j, A i j ≤ B i j) ∧ ¬ (∀ i j, B i j ≤ A i j)
  le_refl A := fun i j => le_refl (A i j)
  le_trans A B C hAB hBC := fun i j => le_trans (hAB i j) (hBC i j)
  lt_iff_le_not_ge A B := Iff.rfl
  le_antisymm A B hAB hBA := by
    funext i j
    exact le_antisymm (hAB i j) (hBA i j)

end Matrix
