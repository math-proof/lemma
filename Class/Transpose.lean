module

public section

/-- Receiver-dispatched transpose.
The postfix `ᵀ` elaborates as `Transpose.transpose`, and the instance on the
receiver chooses the operation. `β` is an `outParam` so the codomain is
determined by the receiver alone: a `Matrix m n α` yields a `Matrix n m α`,
and a tensor yields the shape with its last two axes swapped. -/
class Transpose (α : Type u) (β : outParam (Type v)) where
  /-- Transpose of a term of type `α`. -/
  transpose : α → β
