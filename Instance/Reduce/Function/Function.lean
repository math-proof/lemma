module
public import Class.Algebra.BigOperators.Reduced
@[expose] public section


instance {α γ δ : Type*} [Function.Reduce γ δ] : Function.Reduce (α → γ) (α → δ) :=
  ⟨fun v a => Function.Reduce.reduce (v a)⟩
