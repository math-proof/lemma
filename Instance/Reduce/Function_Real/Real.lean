module
public import Class.Algebra.BigOperators.Reduced
@[expose] public section


instance {α : Type*} [Fintype α] : Function.Reduce (α → ℝ) ℝ := ⟨fun v => ∑ b, v b⟩
