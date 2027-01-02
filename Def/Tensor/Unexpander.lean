module
public import Syntax.Data.Tensor.Stack.Basic
public import Def.Tensor.Tensor_EraseIdx.Nat
@[expose] public section
open Lean


meta section
/-- Infoview: print `([i < n] f i).sum 0` as `∑ i < n, f i`. -/
@[app_unexpander Tensor.sum]
meta def Tensor.sum.unexpand : PrettyPrinter.Unexpander
  | `($_ $X 0) =>
    match X with
    | `([$x < $n] $body) =>
      `(∑ $x < $n, $body)
    | _ =>
      throw ()
  | _ =>
    throw ()
end

meta section
/-- Infoview: print `([i < n] f i).prod 0` as `∏ i < n, f i`. -/
@[app_unexpander Tensor.prod]
meta def Tensor.prod.unexpand : PrettyPrinter.Unexpander
  | `($_ $X 0) =>
    match X with
    | `([$x < $n] $body) =>
      `(∏ $x < $n, $body)
    | _ =>
      throw ()
  | _ =>
    throw ()
end
