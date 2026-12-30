module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.MarkedStepInAMultiMarkedDyckPath.Part2
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[multiMarkedCountEq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MarkedStepInAMultiMarkedDyckPath.lean)
-/
@[path]
private lemma main
  {P : MultiMarkedDyckPath} :
-- imply
  multiMarkedCountE P.steps = multiMarkedCountVert P.steps :=
-- proof
  P.diagonal_endpoint


/--
[multiMarkedCountEq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MarkedStepInAMultiMarkedDyckPath.lean)
-/
public abbrev MetaMathlibExt.multiMarkedCountEq := @_root_.main


/--
[multiMarkedVertShifted_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MarkedStepInAMultiMarkedDyckPath.lean)
-/
@[path]
private lemma multiMarkedVertShifted_eq_path
  {l : List MultiMarkedStep} :
-- imply
  multiMarkedCountVert l + multiMarkedShiftedIndexSum l =
    multiMarkedCountPlainN l + multiMarkedIndexSum l := by
-- proof
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | E =>
      simp only [multiMarkedCountVert, multiMarkedShiftedIndexSum,
        multiMarkedCountPlainN, multiMarkedIndexSum]
      exact ih
    | N =>
      simp only [multiMarkedCountVert, multiMarkedShiftedIndexSum,
        multiMarkedCountPlainN, multiMarkedIndexSum]
      omega
    | marked t h =>
      simp only [multiMarkedCountVert, multiMarkedShiftedIndexSum,
        multiMarkedCountPlainN, multiMarkedIndexSum]
      omega


/--
[multiMarkedVertShifted_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MarkedStepInAMultiMarkedDyckPath.lean)
-/
public abbrev MetaMathlibExt.multiMarkedVertShifted_eq := @_root_.multiMarkedVertShifted_eq_path


/--
[multiMarkedSizeEq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MarkedStepInAMultiMarkedDyckPath.lean)
-/
@[path]
private lemma multiMarkedSizeEq_path
  {P : MultiMarkedDyckPath} :
-- imply
  multiMarkedSize P.steps =
    multiMarkedCountPlainN P.steps + multiMarkedIndexSum P.steps := by
-- proof
  unfold multiMarkedSize
  have h := multiMarkedVertShifted_eq_path P.steps
  have he := main P
  omega


-- created on 2026-10-20
-- updated on 2026-12-30