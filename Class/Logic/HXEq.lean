module

@[expose] public section

/-- Heterogeneous approximate equality of two terms whose types need not agree.
`≈` is the same-type version of approximate equality, while `≐` is the heterogeneous version.
The meaning of `a ≐ b` is supplied by an `HXEq` instance on those types. -/
class HXEq (α : Sort u) (β : Sort v) where
  /-- `a ≐ b` asserts that `a` and `b` are heterogeneously approximately equal. -/
  hXEq : α → β → Prop
