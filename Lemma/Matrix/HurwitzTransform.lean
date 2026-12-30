module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.LinearAlgebra.HurwitzTransform
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[hurwitzEntry_eq_zero_of_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/HurwitzTransform.lean)
-/
@[path]
private lemma main
  [CommRing R]
  {a b : ℕ → R}
  {i j : ℕ}
-- given
  (h : 2 * j + 2 ≤ i) :
-- imply
  hurwitzEntry a b i j = 0 := by
-- proof
  simp [hurwitzEntry, h]


/--
[hurwitzEntry_eq_zero_of_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/HurwitzTransform.lean)
-/
public abbrev MetaMathlibExt.hurwitzEntry_eq_zero_of_le := @_root_.main



/--
[hurwitzEntry_of_even](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/HurwitzTransform.lean)
-/
@[path]
private lemma hurwitzEntry_of_even_path
  [CommRing R]
  {a b : ℕ → R}
  {i j : ℕ}
-- given
  (h : ¬2 * j + 2 ≤ i)
  (he : i % 2 = 0) :
-- imply
  hurwitzEntry a b i j = a (j - i / 2) := by
-- proof
  simp [hurwitzEntry, h, he]


/--
[hurwitzEntry_of_even](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/HurwitzTransform.lean)
-/
public abbrev MetaMathlibExt.hurwitzEntry_of_even := @_root_.hurwitzEntry_of_even_path



/--
[hurwitzEntry_of_odd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/HurwitzTransform.lean)
-/
@[path]
private lemma hurwitzEntry_of_odd_path
  [CommRing R]
  {a b : ℕ → R}
  {i j : ℕ}
-- given
  (h : ¬2 * j + 2 ≤ i)
  (ho : i % 2 ≠ 0) :
-- imply
  hurwitzEntry a b i j = b (j - (i - 1) / 2) := by
-- proof
  simp [hurwitzEntry, h, ho]


/--
[hurwitzEntry_of_odd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/HurwitzTransform.lean)
-/
public abbrev MetaMathlibExt.hurwitzEntry_of_odd := @_root_.hurwitzEntry_of_odd_path



/--
[hurwitz_half_le_of_even](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/HurwitzTransform.lean)
-/
@[path]
private lemma hurwitz_half_le_of_even_path
  [CommRing R]
  {i j : ℕ}
-- given
  (h : ¬2 * j + 2 ≤ i)
  (he : i % 2 = 0) :
-- imply
  i / 2 ≤ j := by
-- proof
  omega


/--
[hurwitz_half_le_of_even](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/HurwitzTransform.lean)
-/
public abbrev MetaMathlibExt.hurwitz_half_le_of_even := @_root_.hurwitz_half_le_of_even_path



/--
[hurwitz_pred_half_le_of_odd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/HurwitzTransform.lean)
-/
@[path]
private lemma hurwitz_pred_half_le_of_odd_path
  [CommRing R]
  {i j : ℕ}
-- given
  (h : ¬2 * j + 2 ≤ i)
  (ho : i % 2 ≠ 0) :
-- imply
  (i - 1) / 2 ≤ j := by
-- proof
  omega


/--
[hurwitz_pred_half_le_of_odd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/HurwitzTransform.lean)
-/
public abbrev MetaMathlibExt.hurwitz_pred_half_le_of_odd := @_root_.hurwitz_pred_half_le_of_odd_path



/--
[hurwitzTransform_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/HurwitzTransform.lean)
-/
@[path]
private lemma hurwitzTransform_zero_path
  [CommRing R]
  {a b : ℕ → R} :
-- imply
  hurwitzTransform a b 0 = a 0 := by
-- proof
  unfold hurwitzTransform hurwitzMatrix
  rw [Matrix.det_fin_one]
  simp [Matrix.of_apply, hurwitzEntry]


/--
[hurwitzTransform_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/HurwitzTransform.lean)
-/
public abbrev MetaMathlibExt.hurwitzTransform_zero := @_root_.hurwitzTransform_zero_path



/--
[hurwitzTransform_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/HurwitzTransform.lean)
-/
@[path]
private lemma hurwitzTransform_one_path
  [CommRing R]
  {a b : ℕ → R} :
-- imply
  hurwitzTransform a b 1 = a 0 * b 1 - a 1 * b 0 := by
-- proof
  unfold hurwitzTransform hurwitzMatrix
  rw [Matrix.det_fin_two]
  simp [Matrix.of_apply, hurwitzEntry]


-- created on 2026-10-20
-- updated on 2026-12-30