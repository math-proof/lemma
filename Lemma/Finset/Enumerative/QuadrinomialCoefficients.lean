module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.QuadrinomialCoefficients
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open scoped BigOperators
open MetaMathlibExt


/--
[quadrinomialCoeff_eq_zhangVSum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/QuadrinomialCoefficients.lean)
-/
@[path]
private lemma main
  {n : ℕ} :
-- imply
  quadrinomialCoeff n = zhangVSum n 1 1 0 0 0 := by
-- proof
  simp [quadrinomialCoeff, zhangVSum]

/--
[quadrinomialCoeff_eq_zhangVSum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/QuadrinomialCoefficients.lean)
-/
public abbrev MetaMathlibExt.quadrinomialCoeff_eq_zhangVSum := @_root_.main


-- created on 2026-10-20
-- updated on 2026-12-29
