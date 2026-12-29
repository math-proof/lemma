module

public import Def.Data.Tensor.Defs.Part3
public import Def.ListNat.ListNat.ListNat
public import Def.Data.Vector.Basic.Part2
public import Lemma.List.ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength

@[expose] public section
open Tensor List


/--
[torch.repeat_interleave](https://docs.pytorch.org/docs/stable/generated/torch.repeat_interleave.html)
[numpy.repeat](https://numpy.org/doc/stable/reference/generated/numpy.repeat.html)

given :

X : Tensor α [s₀, s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉]

t' = X.repeat 3 4

t': Tensor α [s₀, s₁, s₂, s₃, s₄ * 3, s₅, s₆, s₇, s₈, s₉]

the following eqaulity holds:
∀ X : Fin 3,
  X[i₀, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉] = t'[i₀, i₁, i₂, i₃, i₄ + s₄ * X, i₅, i₆, i₇, i₈, i₉]
-/
def Tensor.repeat (X : Tensor α s) (dim : Fin s.length) (n : ℕ) : Tensor α (s.set dim (n * s[dim])) :=
  ⟨cast (by simp [ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength dim.isLt]) ((X.data.splitAt dim).map (·.repeat n)).flatten⟩

/-- The `NDArray` counterpart of `Tensor.repeat`, acting directly on flat function data. -/
def NDArray.repeat (X : NDArray α s) (dim : Fin s.length) (n : ℕ) : NDArray α (s.set dim (n * s[dim])) :=
  have hprod : (s.set dim (n * s[dim])).prod =
      (s.take dim).prod * (n * (s.drop dim).prod) :=
    ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength dim.isLt n
  ⟨cast (congrArg (fun k => Fin k → α) hprod.symm)
    (Function.flatten fun i => Function.repeat (Function.splitAt X.data dim i) n)⟩

