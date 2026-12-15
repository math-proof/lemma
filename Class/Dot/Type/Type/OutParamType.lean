module

@[expose] public section

class Dot (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  dot : α → β → γ

infixr:72 (name := termDot) " ⬝ " => Dot.dot
