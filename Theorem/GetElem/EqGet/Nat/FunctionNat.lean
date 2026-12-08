module
public import Instance.GetElem.FunctionNat.Nat.Type.Fun_True
@[expose] public section


namespace GetElem

/-- The instance above is definitional, so `simp` can also reduce a Nat-indexed read. -/
@[simp] theorem nat_apply {α : Type*} (f : ℕ → α) (i : ℕ) :
    f[i] = f i :=
  rfl

end GetElem
