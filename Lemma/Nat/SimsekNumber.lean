module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.SimsekNumber
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[simsekNumber_eq_sum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SimsekNumber.lean)
-/
@[path]
private lemma main
  {n k : Nat}
  {lam : ℂ} :
-- imply
  simsekNumber n k lam =
      ((k.factorial : ℂ))⁻¹ *
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (((j : ℂ) ^ n) * (lam ^ j)) :=
-- proof
  rfl


/--
[simsekNumber_eq_sum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SimsekNumber.lean)
-/
public abbrev MetaMathlibExt.simsekNumber_eq_sum := @_root_.main


/--
[simsekNumber_zero_k](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SimsekNumber.lean)
-/
@[path]
private lemma simsekNumber_zero_k_path
  {n : Nat}
  {lam : ℂ} :
-- imply
  simsekNumber n 0 lam = (0 : ℂ) ^ n := by
-- proof
  unfold simsekNumber
  simp


/--
[simsekNumber_zero_k](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SimsekNumber.lean)
-/
public abbrev MetaMathlibExt.simsekNumber_zero_k := @_root_.simsekNumber_zero_k_path


/--
[simsekNumber_zero_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SimsekNumber.lean)
-/
@[path]
private lemma simsekNumber_zero_zero_path
  {lam : ℂ} :
-- imply
  simsekNumber 0 0 lam = 1 := by
-- proof
  unfold simsekNumber
  simp


-- created on 2026-10-20
-- updated on 2026-12-30