module
public import Structure.Algebra.Power
@[expose] public section


namespace FinsetPow

instance [HPow α ℕ α] : CoeFun (FinsetPow α) (fun _ => ℕ → α) where
  coe p := fun i => p.base ^ i

end FinsetPow
