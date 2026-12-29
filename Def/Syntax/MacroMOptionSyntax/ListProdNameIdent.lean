module
public import Def.Macro.MacroMTerm.Syntax.ListProdNameIdent
public import Def.Macro.Bool.Syntax.ListProdNameIdent
@[expose] public section


/-- If `stx` is nested `𝔼[xs : π](b | ys,*)` whose conditioner heads are all in `aliases`,
rewrite to the observation / `condEvent` form. Returns `none` when `stx` is not that
RA-`𝔼` shape. Non-aliasable RA conditioners return the original node unchanged (caller
still `mapChildren`s). Standalone (empty aliases) never reaches here. -/
meta def Lean.Syntax.rewriteNestedExpectRA
    (stx : Syntax) (aliases : List (Name × Ident)) : MacroM (Option Syntax) := do
  -- Use the parser kinds directly so the grammar modules can import this helper.
  let .node info `«term𝔼[_:_](_|_)» args := stx | return none
  let ys := stx[8].getSepArgs
  if !ys.all (Expectation.Macro.isAliasable aliases) then
    return some stx
  if ys.isEmpty then
    Macro.throwError "𝔼[…](… | …) requires at least one conditioning term"
  let y ← ys.mapM (Expectation.Macro.applyAlias aliases)
  let y0 ← ys.mapM Expectation.Macro.getElemAsApp
  -- Reuse the original prefix through the bar and the closing parenthesis.
  let head := args.extract 0 8 ++ #[y[0]!.raw, mkAtom "=", y0[0]!.raw]
  if ys.size == 1 then
    return some (.node info `«term𝔼[_:_](_|_=_)» (head.push stx[9]))
  let mut rest := #[]
  for i in [1:ys.size] do
    if i > 1 then rest := rest.push (mkAtom "∧")
    rest := rest.push (mkGroupNode #[y[i]!.raw, mkAtom "=", y0[i]!.raw])
  return some (.node info `«term𝔼[_:_](_|_=_∧_=_∧)»
    (head ++ #[mkAtom "∧", mkNullNode rest, stx[9]]))
