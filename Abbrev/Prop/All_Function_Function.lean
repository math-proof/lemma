module
public import Mathlib.Order.DirectedInverseSystem
@[expose] public section


abbrev IsAnInverseSystem {ι : Type*} [Preorder ι] {F : ι → Type*}
    (f : ∀ ⦃i j : ι⦄, i ≤ j → F j → F i) : Prop :=
  InverseSystem f
