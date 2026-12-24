module

public import Lemma.List.Append.of.Eq
public import Lemma.List.AppendAppend.eq.Append_Append
public import Lemma.List.Drop.eq.ListGet.of.GtLength_0
public import Lemma.List.DropLast.eq.Take_SubLength_1
public import Lemma.List.EqAppendTake__ListGet.of.GeLength_2
public import Lemma.List.EraseIdx.eq.Append_Drop_Add_1
public import Lemma.List.EraseIdxAppend.eq.Append_EraseIdx.of.LeLength
public import Lemma.List.ZipWith_Append.eq.AppendZipWithS
public import Lemma.List.ZipWith__Append.eq.AppendZipWithS
public import Instance.Data.Tensor.Tensor
public import Def.Data.Tensor.Sum
public import Def.LinearAlgebra.Matrix.Matmul
@[expose] public section

open List Tensor


/--
Tensor matrix product (`⬝ᵥ`).
-/
instance [Mul α] [Add α] [Zero α] : Dot (Tensor α s) (Tensor α s') (Tensor α (matmul_shape s s')) := ⟨einsum⟩

instance [Mul α] [Add α] [Zero α] : Dot (NDArray α [n]) (NDArray α [n']) (NDArray α []) :=
  ⟨fun A B =>
    let n := n ⊔ n'
    let A' : NDArray α [n] := A.resize ⟨0, by grind⟩ n
    let B' : NDArray α [n] := B.resize ⟨0, by grind⟩ n
    (A' * B').sum 0⟩

instance (priority := low) [Mul α] [Add α] [Zero α] :
    Dot (NDArray α s) (NDArray α s') (NDArray α (matmul_shape s s')) :=
  ⟨NDArray.einsum⟩

/-- Flat `Fin n → α` dot in index order, for non-commutative addition. -/
instance (priority := 50) [Mul α] [Add α] [Zero α] : Dot (Fin n → α) (Fin n → α) α where
  dot v w := NDArray.sum.go n (fun i => v i * w i)

