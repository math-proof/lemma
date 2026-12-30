module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.GeneralizedSylvester
open Nat
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[generalizedSylvester_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/GeneralizedSylvester.lean)
-/
@[path]
private lemma main
  {n : ℕ} :
-- imply
  generalizedSylvester n 0 = n + 1 :=
-- proof
  rfl


/--
[generalizedSylvester_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/GeneralizedSylvester.lean)
-/
public abbrev Nat.generalizedSylvester_zero := @_root_.main


/--
[generalizedSylvester_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/GeneralizedSylvester.lean)
-/
@[path]
private lemma generalizedSylvester_succ_path
  {n k : ℕ} :
-- imply
  generalizedSylvester n (k + 1) =
      generalizedSylvester n k ^ 2 - generalizedSylvester n k + 1 :=
-- proof
  rfl


/--
[generalizedSylvester_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/GeneralizedSylvester.lean)
-/
public abbrev Nat.generalizedSylvester_succ := @_root_.generalizedSylvester_succ_path


/--
[generalizedSylvester_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/GeneralizedSylvester.lean)
-/
@[path]
private lemma generalizedSylvester_pos_path
  {n k : ℕ} :
-- imply
  0 < generalizedSylvester n k := by
-- proof
  induction k with
  | zero => simp [generalizedSylvester]
  | succ k ih =>
    rw [generalizedSylvester]
    have ha : 0 < generalizedSylvester n k := ih
    have hsq : generalizedSylvester n k ≤ generalizedSylvester n k ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_self _
    omega


-- created on 2026-10-20
-- updated on 2026-12-30