module

@[expose] public section

/-- Heterogeneous equality of two terms whose types need not agree.
The meaning of `a ＝ b` is supplied by a `HEqual` instance on those types. -/
class HEqual (α : Sort u) (β : Sort v) where
  /-- `a ＝ b` asserts that `a` and `b` are heterogeneously equal. -/
  hEqual : α → β → Prop
