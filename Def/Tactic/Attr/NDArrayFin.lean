module

public import Lean
public meta import Lean
public meta import Def.Lean.Environment
public meta import Def.Lean.Name
public meta import Def.ListString.ListString.Bool
public meta import Def.Expr.ProdExprS.Nat.FunctionExprS.Expr
public meta import Def.Expr.ProdListProdBool_Expr.Bool.Nat.Expr

public meta section

open Lean Lean.Meta

namespace Lean.NDArrayFin

/--
Name of the equation-form (`fin`) provider for an NDArray companion declared as
`declName` (typically the private lemma `ndarray`).

The equation suffix is inserted *before* the companion suffix, so a companion
`ndarray` in module `Tensor.GetCast.as.Get.of.Eq.GtLength_0` yields
`Tensor.GetCast.as.Get.of.Eq.GtLength_0.fin.ndarray` instead of the
`@[fin]` attribute's `….ndarray.fin`.
-/
def finName (module : Name) (declName : Name) : Name :=
  (module.str "fin").lemmaName declName

/--
Name of the cast-equation-form (`cast.fin`) provider for an NDArray companion.

Mirrors the `@[cast.fin]` path computation (`List.castPath` then `.fin`) but
places the companion suffix (e.g. `ndarray`) last:
`Tensor.GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin.ndarray`.
-/
def castFinName (moduleTokens : List String) (declName : Name) (comm : Bool := true) : Name :=
  let castPath := (List.castPath moduleTokens comm).foldl Name.str default
  (castPath.str "fin").lemmaName declName

/--
Generate the equation-form NDArray providers for the private companion
`declName` without copying its proof:

* `fin`     — `GetElem.getElem` reads rewritten to `.get` (`Expr.subst` with
  `Lean.Expr.getElem2get`), named by `finName`;
* `cast.fin` — the cast equality from the `≃` statement followed by the same
  `fin` rewrite, named by `castFinName`.

This is the NDArray-safe counterpart of the `@[fin]` / `@[cast.fin]` builtin
attributes: those append `.fin` after the declaration suffix (producing
`….ndarray.fin`) and previously panicked on NDArray `GetElem` collections.
Returns the names actually added.
-/
def addProviders (declName : Name) (comm : Bool := true)
    (doFin : Bool := true) (doCastFin : Bool := true) : CoreM (Array Name) := do
  let decl ← withoutExporting do getConstInfo declName
  let levelParams := decl.levelParams
  let self := Expr.const declName (levelParams.map .param)
  let mut added : Array Name := #[]
  if doFin then
    let (type, value) := Expr.subst decl.type self Lean.Expr.getElem2get 0
    let name := finName (← getEnv).module declName
    addAndCompile <| .thmDecl {
      name := name
      levelParams := levelParams
      type := type
      value := value
    }
    added := added.push name
  if doCastFin then
    let (_, castType, castValue) := Expr.cast decl.type self 0 comm
    let (type, value) := Expr.subst castType castValue Lean.Expr.getElem2get 0
    let name := castFinName (← getEnv).moduleTokens declName comm
    addAndCompile <| .thmDecl {
      name := name
      levelParams := levelParams
      type := type
      value := value
    }
    added := added.push name
  return added

end Lean.NDArrayFin

open Lean Elab Command in
/--
`#ndarray_fin_providers ndarray` generates the `.fin.ndarray` and
`<cast-path>.fin.ndarray` equation providers for the private NDArray companion
`ndarray` declared in the same module. Place it immediately after the lemma.
-/
elab "#ndarray_fin_providers " n:ident : command => liftTermElabM do
  let declName ← resolveGlobalConstNoOverload n
  let _ ← Lean.NDArrayFin.addProviders declName
