module
public import Instance.HAdd.Matrix_Fin.Matrix_Fin.Matrix_Fin
@[expose] public section


namespace Matrix

@[simp] theorem add_fin_left_apply
    {l l' n : ℕ} {α : Type*} [Add α] [Zero α]
    (A : Matrix (Fin l) (Fin n) α) (B : Matrix (Fin l') (Fin n) α)
    (i : Fin l) (j : Fin n) :
    (A + B) i j = A i j + if h : (i : ℕ) < l' then B ⟨i, h⟩ j else 0 :=
  rfl

end Matrix
