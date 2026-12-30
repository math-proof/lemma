module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.NumberTheory.MultipleZeta.Index.Part2
open MetaMathlibExt.MultipleZeta
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isAdmissible_nil](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/MultipleZeta/Index.lean)
-/
@[path]
private lemma main
  :
-- imply
  ¬IsAdmissible [] := by
-- proof
  simp [IsAdmissible]


/--
[isAdmissible_nil](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/MultipleZeta/Index.lean)
-/
public abbrev MetaMathlibExt.MultipleZeta.isAdmissible_nil := @_root_.main



/--
[isAdmissible_cons_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/MultipleZeta/Index.lean)
-/
@[path]
private lemma isAdmissible_cons_iff_path
  {t : List ℕ}
-- given
  (h : ℕ) :
-- imply
  IsAdmissible (h :: t) ↔ 2 ≤ h ∧ ∀ x ∈ t, 0 < x := by
-- proof
  rfl


/--
[isAdmissible_cons_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/MultipleZeta/Index.lean)
-/
public abbrev MetaMathlibExt.MultipleZeta.isAdmissible_cons_iff := @_root_.isAdmissible_cons_iff_path


/--
[Index.isAdmissible_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/MultipleZeta/Index.lean)
-/
@[path]
private lemma Index_isAdmissible_iff_eq_path
  {index : Index} :
-- imply
  index.IsAdmissible ↔ IsAdmissible index.entries := by
-- proof
  apply MetaMathlibExt.MultipleZeta.Index.isAdmissible_iff index


/--
[Index.isAdmissible_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/MultipleZeta/Index.lean)
-/
public abbrev Index_isAdmissible_iff_eq := @_root_.Index_isAdmissible_iff_eq_path

/--
[toList_hoffmanBlock](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/MultipleZeta/Index.lean)
-/
@[path]
private lemma toList_hoffmanBlock_eq_path
  {k : PNat} :
-- imply
  FreeMonoid.toList (hoffmanBlock k) =
      List.replicate (k.val - 1) false ++ [true] := by
-- proof
  apply MetaMathlibExt.MultipleZeta.toList_hoffmanBlock k


-- created on 2026-10-20
-- updated on 2026-12-30