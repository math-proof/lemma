module
@[expose] public section
open Lean


/-- Binder for the unpacked nest: the unique source ident when there is a single
variable, so `x[k]` pretty-prints as `x_k` rather than `integ_k`.
A joint product still uses `joint` (`integ` / `rest`). -/
meta def Expectation.Macro.nestBinder (xs : Array Syntax) (joint : Name) : Ident :=
  match xs.toList with
  | [x] => ⟨x⟩
  | _ => mkIdent joint
