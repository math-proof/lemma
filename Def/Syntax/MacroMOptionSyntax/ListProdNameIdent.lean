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
  let head := args.extract 0 8
  let mut observations := #[]
  for i in [:ys.size] do
    if i > 0 then observations := observations.push (mkAtom "∧")
    observations := observations.push (mkGroupNode #[y[i]!.raw, mkAtom "=", y0[i]!.raw])
  return some (.node info `«term𝔼[_:_](_|_=_∧)»
    (head ++ #[mkNullNode observations, stx[9]]))
