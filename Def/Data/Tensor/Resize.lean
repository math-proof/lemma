module

public import Def.Data.Tensor.Defs.Part4
public import Def.Data.Vector.Basic.Part2
public import Init.Data.List.Nat.Prod
public import Lemma.List.ProdSet.eq.MulProd_Mul_Prod.of.GtLength

@[expose] public section
open List Tensor


/-!
Methods on `Tensor` mirroring methods of the Python class `torch.Tensor`
(e.g. the in-place `torch.Tensor.resize_`).
-/


/--
[numpy.resize](https://numpy.org/doc/stable/reference/generated/numpy.resize.html)
The closest PyTorch API is the `torch.Tensor` method
[`resize_`](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.resize_.html);
there is no top-level `torch.resize`.
-/
def Tensor.resize [Zero α] (X : Tensor α s) (dim : Fin s.length) (n : ℕ) : Tensor α (s.set dim n) :=
  ⟨cast (congrArg (List.Vector α) ((ProdSet.eq.MulProd_Mul_Prod.of.GtLength dim.isLt n).symm)) ((X.data.splitAt dim).map (·.resize (n * (s.drop dim.succ).prod))).flatten⟩

/-- Same axis resize as `Tensor.resize`, indexed by `Fin`. -/
def NDArray.resize [Zero α] (X : NDArray α s) (dim : Fin s.length) (n : ℕ) : NDArray α (s.set dim n) :=
  let Xt : Tensor α s := ⟨List.Vector.ofFn X.data⟩
  ⟨fun i => (Xt.resize dim n).data.get i⟩

