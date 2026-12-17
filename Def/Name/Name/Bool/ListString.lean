module
public import Def.ListString.ListString.Bool
@[expose] public section
open Lean


/-- Generated declaration name for an `And.left` or `And.right` projection. -/
def Name.andProjName (moduleTokens : List String) (declName : Name) (left : Bool) : Name :=
  ((moduleTokens.andProjTokens left).foldl Name.str default).lemmaName declName

/--
Generated declaration name for an `And.right.left` / `And.right.right` projection.

`Section.Type1.Type2.Type3.of.Givens` maps to `Section.Type2.of.Givens` (right.left) or
`Section.Type3.of.Givens` (right.right). When `Type2 = Type3` both targets coincide, nest
under the outer right conjunct: `.snd.fst` / `.snd.snd` (not a flat `.fst` / `.snd`).
-/
def Name.andRightProjName (moduleTokens : List String) (declName : Name) (left : Bool) : Name :=
  let leftTokens := moduleTokens.andRightLeftTokens
  let rightTokens := moduleTokens.andRightRightTokens
  let base := (if left then leftTokens else rightTokens).foldl Name.str default
  let base :=
    if leftTokens == rightTokens then
      (base.str "snd").str (if left then "fst" else "snd")
    else
      base
  base.lemmaName declName

/--
Generated declaration name for an `mp.left` / `mp.right` projection.

Applies the `mp` transformation to the source tokens (replacing `is` with `of`),
then drops the appropriate conjunct type. Mirrors `Name.andProjName` for the
`Type1.is.Type2.Type3` biconditional shape.
-/
def Name.mpProjName (moduleTokens : List String) (declName : Name) (left : Bool) : Name :=
  let leftTokens := moduleTokens.mpProjTokens true
  let rightTokens := moduleTokens.mpProjTokens false
  let base := (if left then leftTokens else rightTokens).foldl Name.str default
  let base :=
    if leftTokens == rightTokens then
      base.str (if left then "fst" else "snd")
    else
      base
  base.lemmaName declName
