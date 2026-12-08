module
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
@[expose] public section


namespace GetElem

/-- The instance above is definitional, so `simp` can also reduce a Nat-indexed read. -/
@[simp] theorem fin_apply {n : ℕ} {α : Type*} (f : Fin n → α) (i : ℕ) (h : i < n) :
    f[i] = f ⟨i, h⟩ :=
  rfl

end GetElem
