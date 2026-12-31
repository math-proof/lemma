module
public meta import Lean
public import Theorem.LinearAlgebra.Matrix.OfFun
public import Syntax.Term.Stack
public import Def.Matrix.Unexpander
public import Instance.Data.Tensor.Tensor
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.Stack.Unexpander
public import Def.Tensor.Unexpander
public import Instance.GetElem.Tensor_Cons.Fin.Tensor.Fun_True
public import Def.FunctionFin_Tensor.Tensor_Cons
public meta section
open Lean Elab Term Meta


/-- Select the second axis of an NDArray while retaining its first axis and trailing shape. -/
elab_rules : term
  | `($x[:, $j]) => do
    let saved ← saveState
    let type? ← try
        let receiver ← withoutErrToSorry <| elabTerm x none
        pure (some (← instantiateMVars (← inferType receiver)))
      catch _ => pure none
    saved.restore
    let some type := type? | throwUnsupportedSyntax
    if type.isMVar then tryPostpone
    let type ← whnfR type
    unless type.isAppOfArity ``NDArray 2 do throwUnsupportedSyntax
    let shape ← whnfR type.appArg!
    unless shape.isAppOfArity ``List.cons 3 do throwUnsupportedSyntax
    let m := shape.getAppArgs[1]!
    let tail ← whnfR shape.appArg!
    unless tail.isAppOfArity ``List.cons 3 do throwUnsupportedSyntax
    let n := tail.getAppArgs[1]!
    withFreshMacroScope do
      elabTerm (← `(NDArray.Stack $(← exprToSyntax m) fun p =>
        $x[p][($j : Fin $(← exprToSyntax n))])) none
