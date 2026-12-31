import Instance.LinearAlgebra.Matrix.Matmul
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Init.Data.List.Nat.Prod
import Def.Tensor.Tensor_EraseIdx.Nat
import Instance.Data.Vector.Basic.Dot


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (A : Tensor α [n])
  (B : Tensor α [n']) :
-- imply
  let n := n ⊔ n'
  let A' : Tensor α [n] := A.resize ⟨0, by grind⟩ n
  let B' : Tensor α [n] := B.resize ⟨0, by grind⟩ n
  A ⬝ᵥ B = (A' * B').sum 0 := by
-- proof
  simp [Dot.dot]
  unfold Tensor.einsum
  simp
  rfl

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (A : NDArray α [n])
  (B : NDArray α [n']) :
-- imply
  let n := n ⊔ n'
  let A' : NDArray α [n] := A.resize ⟨0, by grind⟩ n
  let B' : NDArray α [n] := B.resize ⟨0, by grind⟩ n
  A ⬝ᵥ B = (A' * B').sum 0 := by
-- proof
  simp [Dot.dot]
  rfl


-- created on 2026-08-13
-- updated on 2026-11-30
