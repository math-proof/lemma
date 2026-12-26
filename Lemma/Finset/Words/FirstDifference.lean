module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Words.FirstDifference
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open MetaMathlibExt


/--
[length_firstDifferenceList](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Words/FirstDifference.lean)
-/
@[path]
private lemma main
  {w : List (ZMod 2)} :
-- imply
  (firstDifferenceList w).length = w.length - 1 := by
-- proof
  cases w <;> simp [firstDifferenceList]

/--
[length_firstDifferenceList](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Words/FirstDifference.lean)
-/
public abbrev MetaMathlibExt.length_firstDifferenceList := @_root_.main


-- created on 2026-10-20
-- updated on 2026-12-26
