import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons


@[path]
private lemma main
  {s : List ℕ}
-- given
  (v : List.Vector α s.prod)
  (f : α → β) :
-- imply
  (⟨v.map f⟩ : Tensor β s) = (⟨v⟩ : Tensor α s).map f := by
-- proof
  simp [Tensor.map]

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (v : Fin s.prod → α)
  (f : α → β) :
-- imply
  (⟨v.map f⟩ : NDArray β s) = (⟨v⟩ : NDArray α s).map f := by
-- proof
  rfl


-- created on 2026-08-07
-- updated on 2026-12-11
