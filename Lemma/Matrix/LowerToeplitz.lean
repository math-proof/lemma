module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.LinearAlgebra.Matrix.LowerToeplitz
open Matrix
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[lowerToeplitz_apply_of_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LowerToeplitz.lean)
-/
@[path]
private lemma main
  [Zero R]
  {a : ℕ → R}
  {i j : ℕ}
-- given
  (h : j ≤ i) :
-- imply
  lowerToeplitz a i j = a (i - j) := by
-- proof
  simp [lowerToeplitz, h]


/--
[lowerToeplitz_apply_of_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LowerToeplitz.lean)
-/
public abbrev Matrix.lowerToeplitz_apply_of_le := @_root_.main


/--
[lowerToeplitz_apply_of_gt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LowerToeplitz.lean)
-/
@[path]
private lemma lowerToeplitz_apply_of_gt_path
  [Zero R]
  {a : ℕ → R}
  {i j : ℕ}
-- given
  (h : i < j) :
-- imply
  lowerToeplitz a i j = 0 := by
-- proof
  simp [lowerToeplitz, Nat.not_le.mpr h]


/--
[lowerToeplitz_apply_of_gt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LowerToeplitz.lean)
-/
public abbrev Matrix.lowerToeplitz_apply_of_gt := @_root_.lowerToeplitz_apply_of_gt_path


/--
[lowerToeplitz_apply_diag](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LowerToeplitz.lean)
-/
@[path]
private lemma lowerToeplitz_apply_diag_path
  [Zero R]
  {a : ℕ → R}
  {i : ℕ} :
-- imply
  lowerToeplitz a i i = a 0 := by
-- proof
  have h : i ≤ i := Nat.le_refl i
  rw [main h, Nat.sub_self]


-- created on 2026-10-20
-- updated on 2026-12-30