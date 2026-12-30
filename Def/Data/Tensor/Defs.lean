module

public import Def.Tensor.Nat

@[expose] public section
open Bool Nat Int List Lean


@[app_unexpander Tensor.mk]
meta def Tensor.mk.unexpand : PrettyPrinter.Unexpander
  | `($_ $data) => `(⟨$data⟩)
  | _  =>
    throw ()
