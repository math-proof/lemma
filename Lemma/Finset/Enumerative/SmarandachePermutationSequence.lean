module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.SmarandachePermutationSequence
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[smarandacheBlock_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/SmarandachePermutationSequence.lean)
-/
@[path]
private lemma main
  :
-- imply
  smarandacheBlock 1 = [1, 2] := by
-- proof
rfl


/--
[smarandacheBlock_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/SmarandachePermutationSequence.lean)
-/
public abbrev MetaMathlibExt.smarandacheBlock_one := @_root_.main


/--
[smarandacheBlock_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/SmarandachePermutationSequence.lean)
-/
@[path]
private lemma smarandacheBlock_two_path
  :
-- imply
  smarandacheBlock 2 = [1, 3, 4, 2] := by
-- proof
rfl


/--
[smarandacheBlock_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/SmarandachePermutationSequence.lean)
-/
public abbrev MetaMathlibExt.smarandacheBlock_two := @_root_.smarandacheBlock_two_path


/--
[smarandacheBlock_three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/SmarandachePermutationSequence.lean)
-/
@[path]
private lemma smarandacheBlock_three_path
  :
-- imply
  smarandacheBlock 3 = [1, 3, 5, 6, 4, 2] := by
-- proof
rfl


/--
[smarandacheBlock_three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/SmarandachePermutationSequence.lean)
-/
public abbrev MetaMathlibExt.smarandacheBlock_three := @_root_.smarandacheBlock_three_path


/--
[smarandacheBlock_four](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/SmarandachePermutationSequence.lean)
-/
@[path]
private lemma smarandacheBlock_four_path
  :
-- imply
  smarandacheBlock 4 = [1, 3, 5, 7, 8, 6, 4, 2] := by
-- proof
rfl


/--
[smarandacheBlock_four](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/SmarandachePermutationSequence.lean)
-/
public abbrev MetaMathlibExt.smarandacheBlock_four := @_root_.smarandacheBlock_four_path


/--
[smarandachePrefix_three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/SmarandachePermutationSequence.lean)
-/
@[path]
private lemma smarandachePrefix_three_path
  :
-- imply
  smarandachePrefix 3 = [1, 2, 1, 3, 4, 2, 1, 3, 5, 6, 4, 2] := by
-- proof
rfl


/--
[smarandachePrefix_three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/SmarandachePermutationSequence.lean)
-/
public abbrev MetaMathlibExt.smarandachePrefix_three := @_root_.smarandachePrefix_three_path


/--
[smarandachePermutation_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/SmarandachePermutationSequence.lean)
-/
@[path]
private lemma smarandachePermutation_zero_path
  :
-- imply
  smarandachePermutation 0 = 1 := by
-- proof
rfl


/--
[smarandachePermutation_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/SmarandachePermutationSequence.lean)
-/
public abbrev MetaMathlibExt.smarandachePermutation_zero := @_root_.smarandachePermutation_zero_path


/--
[smarandachePermutation_five](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/SmarandachePermutationSequence.lean)
-/
@[path]
private lemma smarandachePermutation_five_path
  :
-- imply
  smarandachePermutation 5 = 2 := by
-- proof
rfl


/--
[smarandachePermutation_five](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/SmarandachePermutationSequence.lean)
-/
public abbrev MetaMathlibExt.smarandachePermutation_five := @_root_.smarandachePermutation_five_path


/--
[smarandachePermutation_eleven](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/SmarandachePermutationSequence.lean)
-/
@[path]
private lemma smarandachePermutation_eleven_path
  :
-- imply
  smarandachePermutation 11 = 2 := by
-- proof
rfl


-- created on 2026-10-20
-- updated on 2026-12-30