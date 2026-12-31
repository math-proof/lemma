module
public meta import Lean
public meta section
open Lean Parser.Term Parser.Command


/-- Register term elaboration rules with the original optional expected type. -/
macro "elab_rules" ":" cat:ident "<=" "?" expectedType:ident alts:(ppLine "|" term " => " term)+ : command => do
  unless cat.getId == `term do
    Macro.throwErrorAt cat "optional expected types require the term category"
  let binder ← withFreshMacroScope (MonadQuotation.addMacroScope expectedType.getId)
  let mut groups : Array (Name × Array (TSyntax ``matchAlt)) := #[]
  for raw in alts do
    let pat : Term := ⟨raw.raw[1]⟩
    let rhs : Term := ⟨← raw.raw[3].replaceM fun stx => do
      if stx.isQuot then
        return some stx
      if stx.isOfKind ``Lean.Parser.Term.syntheticHole && stx[1].getId == expectedType.getId then
        return some (mkIdentFrom stx binder).raw
      return none⟩
    let alt ← `(matchAltExpr| | $pat => $rhs)
    unless pat.raw.isQuot do
      Macro.throwErrorAt pat "expected a quoted syntax pattern"
    let mut kind := pat.raw.getQuotContent.getKind
    if kind.isStr && kind.getString! == "antiquot" then
      kind := kind.getPrefix
    if kind == choiceKind then
      Macro.throwErrorAt pat "ambiguous syntax kind"
    if let some i := groups.findIdx? (fun group => group.1 == kind) then
      groups := groups.modify i fun group => (kind, group.2.push ⟨alt.raw⟩)
    else
      groups := groups.push (kind, #[⟨alt.raw⟩])
  let commands ← groups.mapM fun (kind, rules) => withFreshMacroScope do
    `(@[term_elab $(mkIdent kind)] def optionalElabRules : Lean.Elab.Term.TermElab :=
      fun stx $(mkIdent binder) => match stx with
        $rules:matchAlt* | _ => no_error_if_unused% Lean.Elab.throwUnsupportedSyntax)
  return ⟨mkNullNode (commands.map TSyntax.raw)⟩
