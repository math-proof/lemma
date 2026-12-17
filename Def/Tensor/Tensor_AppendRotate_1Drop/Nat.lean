module
public import Def.Tensor.Tensor_Rotate.Nat
@[expose] public section


def Tensor.permuteHead (X : Tensor α s) (size : ℕ) : Tensor α ((s.take size).rotate 1 ++ s.drop size) :=
  let X : Tensor _ (s.take size) := ⟨X.data.splitAt size⟩
  let X := X.rotate 1
  ⟨cast (by simp_all) X.data.flatten⟩

/-- The `NDArray` counterpart of `Tensor.permuteHead`, acting directly on flat function data. -/
def NDArray.permuteHead (X : NDArray α s) (size : ℕ) :
    NDArray α ((s.take size).rotate 1 ++ s.drop size) :=
  let X : NDArray (Fin (s.drop size).prod → α) (s.take size) :=
    ⟨X.data.splitAt size⟩
  let X := X.rotate 1
  ⟨cast (by simp_all) X.data.flatten⟩
