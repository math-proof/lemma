module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Words.EquilibriousWord
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open MetaMathlibExt


/--
[isEquilibriousWord_reverse](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Words/EquilibriousWord.lean)
-/
@[path]
private lemma main
  {u : List (Fin 2)} :
-- imply
  IsEquilibriousWord u.reverse ↔ IsEquilibriousWord u := by
-- proof
  unfold IsEquilibriousWord
  rw [List.count_reverse, List.count_reverse]

/--
[isEquilibriousWord_reverse](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Words/EquilibriousWord.lean)
-/
public abbrev MetaMathlibExt.isEquilibriousWord_reverse := @_root_.main


-- created on 2026-10-20
-- updated on 2026-12-29
