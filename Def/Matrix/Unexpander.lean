module
public import Syntax.Term.Get_Slice
@[expose] public section
open Lean


@[app_unexpander Matrix.col]
meta def Matrix.col.unexpand : PrettyPrinter.Unexpander
  | `($_ $A $j) => `($A[:, $j])
  | _ => throw ()
