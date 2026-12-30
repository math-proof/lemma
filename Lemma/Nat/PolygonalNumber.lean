module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.NumberTheory.PolygonalNumber
open Nat
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[two_choose_add](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PolygonalNumber.lean)
-/
@[path]
private lemma main (n : ℕ) : 2 * (Nat.choose n 2) + n = n ^ 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hpascal : Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
      simpa [Nat.choose_one_right, Nat.add_comm] using Nat.choose_succ_succ n 1
    have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    omega


/--
[two_choose_add](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PolygonalNumber.lean)
-/
public abbrev Nat.two_choose_add := @_root_.main



/--
[polygonalNumber_at_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PolygonalNumber.lean)
-/
@[path]
private lemma polygonalNumber_at_two_path
  {s : ℕ}
-- given
  (hs : 3 ≤ s) :
-- imply
  polygonalNumber s 2 = s := by
-- proof
  have hc : Nat.choose 2 2 = 1 := by decide
  simp only [polygonalNumber, hc]
  omega


/--
[polygonalNumber_at_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PolygonalNumber.lean)
-/
public abbrev Nat.polygonalNumber_at_two := @_root_.polygonalNumber_at_two_path



/--
[polygonalNumber_at_three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PolygonalNumber.lean)
-/
@[path]
private lemma polygonalNumber_at_three_path
  {s : ℕ}
-- given
  (hs : 3 ≤ s) :
-- imply
  polygonalNumber s 3 = 3 * s - 3 := by
-- proof
  have hc : Nat.choose 3 2 = 3 := by decide
  simp only [polygonalNumber, hc]
  omega


/--
[polygonalNumber_at_three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PolygonalNumber.lean)
-/
public abbrev Nat.polygonalNumber_at_three := @_root_.polygonalNumber_at_three_path



/--
[polygonalNumber_at_four](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PolygonalNumber.lean)
-/
@[path]
private lemma polygonalNumber_at_four_path
  {s : ℕ}
-- given
  (hs : 3 ≤ s) :
-- imply
  polygonalNumber s 4 = 6 * s - 8 := by
-- proof
  have hc : Nat.choose 4 2 = 6 := by decide
  simp [polygonalNumber, hc]
  omega


/--
[polygonalNumber_at_four](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PolygonalNumber.lean)
-/
public abbrev Nat.polygonalNumber_at_four := @_root_.polygonalNumber_at_four_path



/--
[polygonalNumber_three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PolygonalNumber.lean)
-/
@[path]
private lemma polygonalNumber_three_path
  {n : ℕ} :
-- imply
  polygonalNumber 3 n = n * (n + 1) / 2 := by
-- proof
  have h4 : 2 * (Nat.choose n 2) + n = n ^ 2 := main n
  have hmul : n * (n + 1) = n ^ 2 + n := by ring
  simp [polygonalNumber]
  omega


/--
[polygonalNumber_three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PolygonalNumber.lean)
-/
public abbrev Nat.polygonalNumber_three := @_root_.polygonalNumber_three_path



/--
[polygonalNumber_four](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PolygonalNumber.lean)
-/
@[path]
private lemma polygonalNumber_four_path
  (n : ℕ) :
-- imply
  polygonalNumber 4 n = n ^ 2 := by
-- proof
  simpa [polygonalNumber] using main n


/--
[polygonalNumber_four](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PolygonalNumber.lean)
-/
public abbrev Nat.polygonalNumber_four := @_root_.polygonalNumber_four_path



/--
[polygonalNumber_five](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PolygonalNumber.lean)
-/
@[path]
private lemma polygonalNumber_five_path
  {n : ℕ} :
-- imply
  polygonalNumber 5 n = (3 * n ^ 2 - n) / 2 := by
-- proof
  have h4 : 2 * (Nat.choose n 2) + n = n ^ 2 := main n
  simp [polygonalNumber]
  omega


/--
[polygonalNumber_five](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PolygonalNumber.lean)
-/
public abbrev Nat.polygonalNumber_five := @_root_.polygonalNumber_five_path



/--
[polygonalNumber_six](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PolygonalNumber.lean)
-/
@[path]
private lemma polygonalNumber_six_path
  {n : ℕ} :
-- imply
  polygonalNumber 6 n = 2 * n ^ 2 - n := by
-- proof
  have h4 : 2 * (Nat.choose n 2) + n = n ^ 2 := main n
  simp [polygonalNumber]
  omega


/--
[polygonalNumber_six](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PolygonalNumber.lean)
-/
public abbrev Nat.polygonalNumber_six := @_root_.polygonalNumber_six_path


/--
[polygonalNumber_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PolygonalNumber.lean)
-/
@[path]
private lemma polygonalNumber_zero_eq_path
  {s : ℕ} :
-- imply
  polygonalNumber s 0 = 0 := by
-- proof
  apply Nat.polygonalNumber_zero s


/--
[polygonalNumber_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PolygonalNumber.lean)
-/
public abbrev polygonalNumber_zero_eq := @_root_.polygonalNumber_zero_eq_path

/--
[polygonalNumber_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PolygonalNumber.lean)
-/
@[path]
private lemma polygonalNumber_one_eq_path
  {s : ℕ} :
-- imply
  polygonalNumber s 1 = 1 := by
-- proof
  apply Nat.polygonalNumber_one s


-- created on 2026-10-20
-- updated on 2026-12-30