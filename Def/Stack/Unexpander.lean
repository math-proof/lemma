module
public import Syntax.Data.Tensor.Stack.Basic
@[expose] public section
open Lean


meta section
@[app_unexpander Stack]
meta def Stack.unexpand : PrettyPrinter.Unexpander
  | `($_ $n:term fun $x:ident => $body) =>
    `([$x:ident < $n] $body)
  | _ =>
    throw ()
end

meta section
@[app_unexpander NDArray.Stack]
meta def NDArray.Stack.unexpand : PrettyPrinter.Unexpander
  | `($_ $n:term fun $x:ident => $body) =>
    `([$x:ident : $n] $body)
  | _ =>
    throw ()
end
