module

public meta import Lean
public import Instance.Data.Tensor.Tensor
public import Def.Tensor_Cons_Shape.FunctionFin_Tensor_Shape.Nat
public import Def.Tensor.Tensor_Cons_Shape.FunctionFin_Tensor_Shape.Nat

public meta section

open Lean


/-!
Tensor stack sugar.

* `[i < n] body` → `Stack n fun i => body`.
* `[i : n] body` → `NDArray.Stack n fun i => body`.
* `∑ i < n, f i` → `([i < n] f i).sum 0` (priority above Mathlib's bounded `∑`).
* `∏ i < n, f i` → `([i < n] f i).prod 0` (priority above Mathlib's bounded `∏`).

Unscoped so Tensor lemmas get it by importing this module (transitively).
Matrix one-index row sugar uses the same surface form under `open scoped Matrix`
(`Syntax.Term.Stack`). Keep those scopes apart in one file.
-/

syntax "[" binderIdent "<" term "]" term:67 : term



macro_rules
  | `([_ < $n] $body) => `(Stack $n fun _ => $body)
  | `([$x:ident < $n] $body) => `(Stack $n fun $x => $body)

/--
NDArray stack sugar: `[i : n] body` → `NDArray.Stack n fun i => body`.
-/
syntax "[" binderIdent ":" term "]" term:67 : term



macro_rules
  | `([_ : $n] $body) => `(NDArray.Stack $n fun _ => $body)
  | `([$x:ident : $n] $body) => `(NDArray.Stack $n fun $x => $body)

/--
Tensor sum along axis 0 of a stack: `∑ i < n, f i` means `([i < n] f i).sum 0`.
Uses priority above Mathlib's bounded `∑ i < n, …` (Finset.Iio) notation.
-/
syntax (priority := 10000) "∑ " binderIdent "<" term ", " term:67 : term



macro_rules
  | `(∑ _ < $n, $body) => `(([ _ < $n ] $body).sum 0)
  | `(∑ $x:ident < $n, $body) => `(([ $x:ident < $n ] $body).sum 0)

/--
Tensor product along axis 0 of a stack: `∏ i < n, f i` means `([i < n] f i).prod 0`.
Uses priority above Mathlib's bounded `∏ i < n, …` (Finset.Iio) notation.
-/
syntax (priority := 10000) "∏ " binderIdent "<" term ", " term:67 : term



macro_rules
  | `(∏ _ < $n, $body) => `(([ _ < $n ] $body).prod 0)
  | `(∏ $x:ident < $n, $body) => `(([ $x:ident < $n ] $body).prod 0)

-- Unexpander to convert Stack expressions back to custom syntax
@[app_unexpander Stack]
meta def Stack.unexpand : PrettyPrinter.Unexpander
  | `($_ $n:term fun $x:ident => $body) =>
    `([$x:ident < $n] $body)
  | _ =>
    throw ()

-- Unexpander to convert NDArray.Stack expressions back to custom syntax
@[app_unexpander NDArray.Stack]
meta def NDArray.Stack.unexpand : PrettyPrinter.Unexpander
  | `($_ $n:term fun $x:ident => $body) =>
    `([$x:ident : $n] $body)
  | _ =>
    throw ()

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

