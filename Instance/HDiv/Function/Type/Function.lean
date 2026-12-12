module
public import Mathlib.Data.Fintype.Defs
@[expose] public section


/-- `a / c` divides every entry of a finitely indexed `a : ι → α` by the scalar `c`. -/
instance instHDivFintypeFun {ι : Type*} {α : Type u} [Fintype ι] [Div α] :
    HDiv (ι → α) α (ι → α) where
  hDiv a c := fun i => a i / c
