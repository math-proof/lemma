module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.SternSequence
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[stern_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SternSequence.lean)
-/
@[path]
private lemma main
  :
-- imply
  sternSequence 0 = 0 := by
-- proof
  simp only [sternSequence]


/--
[stern_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SternSequence.lean)
-/
public abbrev MetaMathlibExt.stern_zero := @_root_.main


/--
[stern_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SternSequence.lean)
-/
@[path]
private lemma stern_one_path
  :
-- imply
  sternSequence 1 = 1 := by
-- proof
  simp only [sternSequence]


/--
[stern_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SternSequence.lean)
-/
public abbrev MetaMathlibExt.stern_one := @_root_.stern_one_path


/--
[stern_even](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SternSequence.lean)
-/
@[path]
private lemma stern_even_path
  {n : Nat}
-- given
  (hn : 1 ≤ n) :
-- imply
  sternSequence (2 * n) = sternSequence n := by
-- proof
  have h2 : 2 * n = ((2 * n - 2) + 2) := by omega
  rw [h2]
  have hmod : (((2 * n - 2) + 2) % 2) = 0 := by omega
  have hdiv : (((2 * n - 2) + 2) / 2) = n := by omega
  simp only [sternSequence, dite_eq_left hmod, hdiv]


/--
[stern_even](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SternSequence.lean)
-/
public abbrev MetaMathlibExt.stern_even := @_root_.stern_even_path


/--
[stern_odd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SternSequence.lean)
-/
@[path]
private lemma stern_odd_path
  {n : Nat}
-- given
  (hn : 1 ≤ n) :
-- imply
  sternSequence (2 * n + 1) = sternSequence n + sternSequence (n + 1) := by
-- proof
  have h2 : 2 * n + 1 = (((2 * n + 1) - 2) + 2) := by omega
  rw [h2]
  have hne : (((2 * n + 1) - 2) + 2) % 2 ≠ 0 := by omega
  have hdiv : ((((2 * n + 1) - 2) + 2) / 2) = n := by omega
  simp only [sternSequence, dite_eq_right hne, hdiv]


-- created on 2026-10-20
-- updated on 2026-12-30