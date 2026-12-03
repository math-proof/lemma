module
public import Def.ListString.ListString

@[expose] public section

/--
Module-name tokens for an `mp.left` / `mp.right` projection.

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
  let mpTokens := tokens.mp
  let ofIdx := mpTokens.idxOf "of"
  let pre := mpTokens.take ofIdx                  -- [Section, T1, T2]
  let rest := mpTokens.drop (ofIdx + 1)          -- [LHS]
  let secLen := pre.length - 2
  let sectionTypes :=
    if left then pre.take (secLen + 1)            -- [Section, T1]
    else           pre.take secLen ++ [pre.getLast!]  -- [Section, T2]
  sectionTypes ++ "of" :: rest
