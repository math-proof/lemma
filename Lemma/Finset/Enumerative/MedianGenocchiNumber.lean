module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.MedianGenocchiNumber
open scoped BigOperators
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[medianGenocchiOdd_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MedianGenocchiNumber.lean)
-/
@[path]
private lemma main
  :
-- imply
  medianGenocchiOdd 0 = 1 := by
-- proof
  simp [medianGenocchiOdd]


/--
[medianGenocchiOdd_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MedianGenocchiNumber.lean)
-/
public abbrev MetaMathlibExt.medianGenocchiOdd_zero := @_root_.main



/--
[medianGenocchiOdd_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MedianGenocchiNumber.lean)
-/
@[path]
private lemma medianGenocchiOdd_one_path
  :
-- imply
  medianGenocchiOdd 1 = -1 := by
-- proof
  have h : genocchiNumberViaBernoulli 2 = -1 := by
    rw [genocchiNumberViaBernoulli, bernoulli_two]
    norm_num
  simp [medianGenocchiOdd, h]


-- created on 2026-10-20
-- updated on 2026-12-30