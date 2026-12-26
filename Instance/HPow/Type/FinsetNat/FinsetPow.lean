module
public import Structure.Algebra.Power
@[expose] public section


instance [HPow α ℕ α] : HPow α (Finset ℕ) (FinsetPow α) where
  hPow base support := ⟨base, support⟩
