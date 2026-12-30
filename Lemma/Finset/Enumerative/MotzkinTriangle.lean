module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.MotzkinTriangle.Part5
open MetaMathlibExt
open MotzkinRiordanPair
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[entry_zero_right](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
@[path]
private lemma main
  {p : MotzkinRiordanPair}
  {n : ℕ} :
-- imply
  p.entry n 0 = p.g.coeff n := by
-- proof
  simp [entry]


/--
[entry_zero_right](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
public abbrev MetaMathlibExt.MotzkinRiordanPair.entry_zero_right := @_root_.main


/--
[motzkinSquareRoot_coeff_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
@[path]
private lemma motzkinSquareRoot_coeff_one_path :
  PowerSeries.coeff 1 motzkinSquareRoot = -1 := by
  have hs := congrArg (PowerSeries.coeff 1) motzkinSquareRoot_isSquareRoot.1
  norm_num [PowerSeries.coeff_one_mul, motzkinDiscriminant,
    PowerSeries.coeff_X_pow, motzkinSquareRoot_isSquareRoot.2] at hs ⊢
  linarith


/--
[motzkinSquareRoot_coeff_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
public abbrev MetaMathlibExt.motzkinSquareRoot_coeff_one := @_root_.motzkinSquareRoot_coeff_one_path


/--
[motzkinSquareRoot_coeff_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
@[path]
private lemma motzkinSquareRoot_coeff_two_path :
  PowerSeries.coeff 2 motzkinSquareRoot = -2 := by
  have hs := congrArg (PowerSeries.coeff 2) motzkinSquareRoot_isSquareRoot.1
  norm_num [PowerSeries.coeff_mul, Finset.antidiagonal, motzkinDiscriminant,
    PowerSeries.coeff_X, PowerSeries.coeff_X_pow, motzkinSquareRoot_isSquareRoot.2,
    motzkinSquareRoot_coeff_one_path] at hs ⊢
  linarith


/--
[motzkinSquareRoot_coeff_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
public abbrev MetaMathlibExt.motzkinSquareRoot_coeff_two := @_root_.motzkinSquareRoot_coeff_two_path


/--
[motzkinSquareRoot_coeff_three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
@[path]
private lemma motzkinSquareRoot_coeff_three_path :
  PowerSeries.coeff 3 motzkinSquareRoot = -2 := by
  have hs := congrArg (PowerSeries.coeff 3) motzkinSquareRoot_isSquareRoot.1
  norm_num [PowerSeries.coeff_mul, Finset.antidiagonal, motzkinDiscriminant,
    PowerSeries.coeff_X, PowerSeries.coeff_X_pow, motzkinSquareRoot_isSquareRoot.2,
    motzkinSquareRoot_coeff_one_path, motzkinSquareRoot_coeff_two_path] at hs ⊢
  linarith


/--
[motzkinSquareRoot_coeff_three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
public abbrev MetaMathlibExt.motzkinSquareRoot_coeff_three := @_root_.motzkinSquareRoot_coeff_three_path


/--
[motzkinSquareRoot_coeff_four](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
@[path]
private lemma motzkinSquareRoot_coeff_four_path :
  PowerSeries.coeff 4 motzkinSquareRoot = -4 := by
  have hs := congrArg (PowerSeries.coeff 4) motzkinSquareRoot_isSquareRoot.1
  norm_num [PowerSeries.coeff_mul, Finset.antidiagonal, motzkinDiscriminant,
    PowerSeries.coeff_X, PowerSeries.coeff_X_pow, motzkinSquareRoot_isSquareRoot.2,
    motzkinSquareRoot_coeff_one_path, motzkinSquareRoot_coeff_two_path,
    motzkinSquareRoot_coeff_three_path] at hs ⊢
  linarith


/--
[motzkinSquareRoot_coeff_four](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
public abbrev MetaMathlibExt.motzkinSquareRoot_coeff_four := @_root_.motzkinSquareRoot_coeff_four_path


/--
[motzkinG_coeff_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
@[path]
private lemma motzkinG_coeff_zero_path : PowerSeries.coeff 0 motzkinG = 1 := by
  simp [motzkinG, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    motzkinSquareRoot_isSquareRoot.2]


/--
[motzkinG_coeff_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
public abbrev MetaMathlibExt.motzkinG_coeff_zero := @_root_.motzkinG_coeff_zero_path


/--
[motzkinG_coeff_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
@[path]
private lemma motzkinG_coeff_one_path : PowerSeries.coeff 1 motzkinG = 1 := by
  have hg := congrArg (PowerSeries.coeff 1) motzkinG_mul_motzkinSquareRoot
  rw [PowerSeries.coeff_one_mul] at hg
  have hg0 : PowerSeries.constantCoeff motzkinG = 1 := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using motzkinG_coeff_zero_path
  norm_num [motzkinG_coeff_zero_path,
    hg0, motzkinSquareRoot_isSquareRoot.2, motzkinSquareRoot_coeff_one_path] at hg ⊢
  linarith


/--
[motzkinG_coeff_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
public abbrev MetaMathlibExt.motzkinG_coeff_one := @_root_.motzkinG_coeff_one_path


/--
[motzkinG_coeff_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
@[path]
private lemma motzkinG_coeff_two_path : PowerSeries.coeff 2 motzkinG = 3 := by
  have hg := congrArg (PowerSeries.coeff 2) motzkinG_mul_motzkinSquareRoot
  norm_num [PowerSeries.coeff_mul, Finset.antidiagonal, motzkinG_coeff_zero_path,
    motzkinG_coeff_one_path, motzkinSquareRoot_isSquareRoot.2,
    motzkinSquareRoot_coeff_one_path, motzkinSquareRoot_coeff_two_path] at hg ⊢
  linarith


/--
[motzkinG_coeff_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
public abbrev MetaMathlibExt.motzkinG_coeff_two := @_root_.motzkinG_coeff_two_path


/--
[motzkinG_coeff_three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
@[path]
private lemma motzkinG_coeff_three_path : PowerSeries.coeff 3 motzkinG = 7 := by
  have hg := congrArg (PowerSeries.coeff 3) motzkinG_mul_motzkinSquareRoot
  norm_num [PowerSeries.coeff_mul, Finset.antidiagonal, motzkinG_coeff_zero_path,
    motzkinG_coeff_one_path, motzkinG_coeff_two_path, motzkinSquareRoot_isSquareRoot.2,
    motzkinSquareRoot_coeff_one_path, motzkinSquareRoot_coeff_two_path,
    motzkinSquareRoot_coeff_three_path] at hg ⊢
  linarith


/--
[motzkinG_coeff_three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
public abbrev MetaMathlibExt.motzkinG_coeff_three := @_root_.motzkinG_coeff_three_path


/--
[motzkinH_coeff_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
@[path]
private lemma motzkinH_coeff_zero_path : PowerSeries.coeff 0 motzkinH = 0 := by
  norm_num [motzkinH, motzkinSquareRoot_coeff_one_path]


/--
[motzkinH_coeff_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
public abbrev MetaMathlibExt.motzkinH_coeff_zero := @_root_.motzkinH_coeff_zero_path


/--
[motzkinH_coeff_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
@[path]
private lemma motzkinH_coeff_one_path : PowerSeries.coeff 1 motzkinH = 1 := by
  norm_num [motzkinH, PowerSeries.coeff_X, motzkinSquareRoot_coeff_two_path]


/--
[motzkinH_coeff_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
public abbrev MetaMathlibExt.motzkinH_coeff_one := @_root_.motzkinH_coeff_one_path


/--
[motzkinH_coeff_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
@[path]
private lemma motzkinH_coeff_two_path : PowerSeries.coeff 2 motzkinH = 1 := by
  norm_num [motzkinH, PowerSeries.coeff_X, motzkinSquareRoot_coeff_three_path]


/--
[motzkinH_coeff_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
public abbrev MetaMathlibExt.motzkinH_coeff_two := @_root_.motzkinH_coeff_two_path


/--
[motzkinH_coeff_three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
@[path]
private lemma motzkinH_coeff_three_path : PowerSeries.coeff 3 motzkinH = 2 := by
  norm_num [motzkinH, PowerSeries.coeff_X, motzkinSquareRoot_coeff_four_path]


/--
[motzkinH_coeff_three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
public abbrev MetaMathlibExt.motzkinH_coeff_three := @_root_.motzkinH_coeff_three_path


/--
[motzkinTriangle_initial_rows](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
@[path]
private lemma motzkinTriangle_initial_rows_path
  :
-- imply
  [[motzkinTriangle 0 0],
    [motzkinTriangle 1 0, motzkinTriangle 1 1],
    [motzkinTriangle 2 0, motzkinTriangle 2 1, motzkinTriangle 2 2],
    [motzkinTriangle 3 0, motzkinTriangle 3 1,
    motzkinTriangle 3 2, motzkinTriangle 3 3]] =
    [[1], [1, 1], [3, 2, 1], [7, 6, 3, 1]] := by
-- proof
  norm_num [motzkinTriangle, motzkinRiordanPair, MotzkinRiordanPair.entry,
    pow_succ, PowerSeries.coeff_mul, Finset.antidiagonal, motzkinG_coeff_zero_path,
    motzkinG_coeff_one_path, motzkinG_coeff_two_path, motzkinG_coeff_three_path,
    motzkinH_coeff_zero_path, motzkinH_coeff_one_path, motzkinH_coeff_two_path,
    motzkinH_coeff_three_path]


/--
[motzkinTriangle_initial_rows](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
public abbrev MetaMathlibExt.motzkinTriangle_initial_rows := @_root_.motzkinTriangle_initial_rows_path


/--
[motzkinSquareRoot_isSquareRoot](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
@[path]
private lemma motzkinSquareRoot_isSquareRoot_eq_path
  :
-- imply
  IsMotzkinSquareRoot motzkinSquareRoot := by
-- proof
  apply MetaMathlibExt.motzkinSquareRoot_isSquareRoot


/--
[motzkinSquareRoot_isSquareRoot](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
public abbrev motzkinSquareRoot_isSquareRoot_eq := @_root_.motzkinSquareRoot_isSquareRoot_eq_path

/--
[two_mul_X_mul_motzkinH](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
@[path]
private lemma two_mul_X_mul_motzkinH_eq_path
  :
-- imply
  2 * PowerSeries.X * motzkinH = 1 - PowerSeries.X - motzkinSquareRoot := by
-- proof
  apply MetaMathlibExt.two_mul_X_mul_motzkinH


/--
[two_mul_X_mul_motzkinH](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
public abbrev two_mul_X_mul_motzkinH_eq := @_root_.two_mul_X_mul_motzkinH_eq_path

/--
[motzkinG_mul_motzkinSquareRoot](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/MotzkinTriangle.lean)
-/
@[path]
private lemma motzkinG_mul_motzkinSquareRoot_eq_path
  :
-- imply
  motzkinG * motzkinSquareRoot = 1 := by
-- proof
  apply MetaMathlibExt.motzkinG_mul_motzkinSquareRoot


-- created on 2026-10-20
-- updated on 2026-12-30