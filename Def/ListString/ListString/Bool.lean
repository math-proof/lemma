module
public import Def.ListString.ListString
public import Def.ListChar.ListChar
@[expose] public section


/--
Module-name tokens for an `mp.left` / `mp.right` projection.

Compact paths `Section.LHS.is.A.et.B` project to `Section.A.LHS` or
`Section.B.LHS`. Extra premises follow LHS. An explicit `of` stays before LHS.

Given source tokens `[Section, LHS, "is", T1, T2]` (a biconditional whose right-hand
side is a conjunction `T1 ∧ T2`), `List.mp` produces
`[Section, T1, T2, "of", LHS]`. Then:

- `left = true`: drop the second conjunct type `T2` →
  `[Section, T1, "of", LHS]`
- `left = false`: drop the first conjunct type `T1` →
  `[Section, T2, "of", LHS]`

When `T1 = T2` both targets coincide, so a `.fst` / `.snd` suffix is appended.
-/
def List.mpProjTokens (tokens : List String) (left : Bool) : List String :=
  if let [ns, lhs, "is", a, "et", b] := tokens.take 6 then
    let rest := tokens.drop 6
    let sep := if rest.head? == some "of" then ["of"] else []
    [ns, if left then a else b] ++ sep ++ [lhs] ++ rest.drop sep.length
  else
  let mpTokens := (if tokens.contains "of" then tokens else tokens ++ ["of"]).mp
  let ofIdx := mpTokens.idxOf "of"
  let pre := mpTokens.take ofIdx                  -- [Section, T1, T2]
  let rest := mpTokens.drop (ofIdx + 1)          -- [LHS]
  let secLen := pre.length - 2
  let sectionTypes :=
    if left then pre.take (secLen + 1)            -- [Section, T1]
    else           pre.take secLen ++ [pre.getLast!]  -- [Section, T2]
  sectionTypes ++ "of" :: rest

/--
Projection tokens for binary `Section.Type1.et.Type2.Givens` and legacy
`Section.Type1.Type2.of.Givens` paths. Equal conjunct names get `.fst` and
`.snd` suffixes. For a legacy triple, the left projection compares the
first two conjuncts when deciding whether to append `.fst`.
-/
def List.andProjTokens (moduleTokens : List String) (left : Bool) : List String := Id.run do
  if let some i := moduleTokens.splitImplication.1.idxOf? "et" then
    let (pre, rest) := moduleTokens.splitAt i
    if let (lhs :: ns, _ :: rhs :: givens) := (pre.reverse, rest) then
      let base := ns.reverse ++ [(if left then lhs else rhs)] ++ givens
      return if lhs == rhs then base ++ [if left then "fst" else "snd"] else base
  let leftTokens := moduleTokens.andLeftTokens
  let rightTokens := moduleTokens.andRightTokens
  let base := if left then leftTokens else rightTokens
  let (pre, _) := moduleTokens.splitAtOf
  return if left then
    if pre.length ≥ 4 then
      if leftTokens == moduleTokens.andRightLeftTokens then base ++ ["fst"] else base
    else if leftTokens == rightTokens then
      base ++ ["fst"]
    else
      base
  else
    if leftTokens == rightTokens then base ++ ["snd"] else base

def List.castPath (list : List String) (comm : Bool) : List String :=
  match list.splitImplication.1.findIdx? (· == "as") with
  | some i =>
    let ⟨before, rest⟩ := list.splitAt i
    match rest with
    | _ :: fileName :: tail =>
      if comm then
        before ++ ["eq", "Cast_" ++ fileName] ++ tail
      else
        before.dropLast ++ ["Cast_" ++ before.getLast!, "eq", fileName] ++ tail
    | _ =>
      panic! s!"cast attribute requires an `as` segment followed by a file name, got: {list}"
  | none =>
    let first := list[1]!
    if first.startsWith "SEq" then
      let first := String.ofList ((first.drop 3).chars.toList.dropSEqPluralS)
      list[0]! :: first :: ["eq", "Cast"] ++ list.drop 2
    else
      panic! s!"cast attribute requires module path to contain `SEq/as`, got: {list}"
