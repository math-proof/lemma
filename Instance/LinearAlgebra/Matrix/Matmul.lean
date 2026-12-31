module

public import Lemma.List.Append.Eq
public import Lemma.List.AppendAppend.eq.Append_Append
public import Lemma.List.Drop_SubLength_1.eq.Get_SubLength_1.GtLength_0
public import Lemma.List.DropLast.eq.Take_SubLength_1
public import Lemma.List.EqAppendTake__ListGet.of.GeLength_2
public import Lemma.List.EraseIdx.eq.Append_Drop_Add_1
public import Lemma.List.EraseIdxAppend.eq.Append_EraseIdx.of.LeLength
public import Lemma.List.ZipWith_Append.eq.AppendZipWithS
public import Lemma.List.ZipWith__Append.eq.AppendZipWithS
public import Instance.Data.Tensor.Tensor
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
public import Def.Data.Vector.Basic.Part2
public import Init.Data.List.Nat.Prod
public import Def.Tensor.Tensor_EraseIdx.Nat
public import Def.Tensor_Append.Tensor_AppendBroadcastShape.EqLengthS.Tensor_Append
public import Instance.Dot.Tensor.Tensor.Tensor_MatmulShape
@[expose] public section

open List Tensor


instance [Mul α] [Add α] [Zero α] : Dot (NDArray α [n]) (NDArray α [n']) (NDArray α []) :=
  ⟨fun A B =>
    let n := n ⊔ n'
    let A' : NDArray α [n] := A.resize ⟨0, by grind⟩ n
    let B' : NDArray α [n] := B.resize ⟨0, by grind⟩ n
    (A' * B').sum 0⟩

/-- Flat `Fin n → α` dot in index order, for non-commutative addition. -/
instance (priority := 50) [Mul α] [Add α] [Zero α] : Dot (Fin n → α) (Fin n → α) α where
  dot v w := (List.ofFn fun i => v i * w i).sum

