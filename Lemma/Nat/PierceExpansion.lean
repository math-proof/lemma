module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.PierceExpansion.Part2
open PierceExpansion
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[traj_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
@[path]
private lemma main
  {n a : ℕ} :
-- imply
  traj n a 0 = a :=
-- proof
  rfl


/--
[traj_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
public abbrev PierceExpansion.traj_zero := @_root_.main


/--
[traj_succ_of_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
@[path]
private lemma traj_succ_of_eq_zero_path
  {n a j : ℕ}
-- given
  (h : traj n a j = 0) :
-- imply
  traj n a (j + 1) = 0 := by
-- proof
  simp only [traj, ite_eq_left h]


/--
[traj_succ_of_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
public abbrev PierceExpansion.traj_succ_of_eq_zero := @_root_.traj_succ_of_eq_zero_path


/--
[traj_succ_of_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
@[path]
private lemma traj_succ_of_ne_zero_path
  {n a j : ℕ}
-- given
  (h : traj n a j ≠ 0) :
-- imply
  traj n a (j + 1) = n % traj n a j := by
-- proof
  simp only [traj, ite_eq_right h]


/--
[traj_succ_of_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
public abbrev PierceExpansion.traj_succ_of_ne_zero := @_root_.traj_succ_of_ne_zero_path


/--
[traj_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
@[path]
private lemma traj_one_path
  {n t : ℕ}
-- given
  (ht : t ≠ 0) :
-- imply
  traj n t 1 = n % t := by
-- proof
  have h01 : (1 : ℕ) = 0 + 1 := rfl
  have h0 : traj n t 0 ≠ 0 := by
    rwa [main]
  rw [h01, traj_succ_of_ne_zero_path h0, main]


/--
[traj_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
public abbrev PierceExpansion.traj_one := @_root_.traj_one_path


/--
[length_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
@[path]
private lemma length_pos_path
  {n a : ℕ} :
-- imply
  1 ≤ length n a :=
-- proof
  (Nat.find_spec (exists_traj_eq_zero_pos n a)).1


/--
[length_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
public abbrev PierceExpansion.length_pos := @_root_.length_pos_path


/--
[traj_length_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
@[path]
private lemma traj_length_eq_zero_path
  {n a : ℕ} :
-- imply
  traj n a (length n a) = 0 :=
-- proof
  (Nat.find_spec (exists_traj_eq_zero_pos n a)).2


/--
[traj_length_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
public abbrev PierceExpansion.traj_length_eq_zero := @_root_.traj_length_eq_zero_path


/--
[length_le_of_traj_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
@[path]
private lemma length_le_of_traj_eq_zero_path
  {n a j : ℕ}
-- given
  (hj : 1 ≤ j)
  (h : traj n a j = 0) :
-- imply
  length n a ≤ j :=
-- proof
  Nat.find_min' _ ⟨hj, h⟩


/--
[length_le_of_traj_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
public abbrev PierceExpansion.length_le_of_traj_eq_zero := @_root_.length_le_of_traj_eq_zero_path


/--
[traj_ne_zero_of_lt_length](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
@[path]
private lemma traj_ne_zero_of_lt_length_path
  {n a j : ℕ}
-- given
  (hj : 1 ≤ j)
  (hlt : j < length n a) :
-- imply
  traj n a j ≠ 0 := by
-- proof
  have hneg := Nat.find_min _ hlt
  intro h0
  exact hneg ⟨hj, h0⟩


/--
[traj_ne_zero_of_lt_length](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
public abbrev PierceExpansion.traj_ne_zero_of_lt_length := @_root_.traj_ne_zero_of_lt_length_path


/--
[length_le_maxLength](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
@[path]
private lemma length_le_maxLength_path
  {n a : ℕ}
-- given
  (ha : a ∈ Finset.Icc 1 n) :
-- imply
  length n a ≤ maxLength n :=
-- proof
  Finset.le_sup ha


/--
[length_le_maxLength](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
public abbrev PierceExpansion.length_le_maxLength := @_root_.length_le_maxLength_path


/--
[maxLength_le_of_forall](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
@[path]
private lemma maxLength_le_of_forall_path
  {n L : ℕ}
-- given
  (h : ∀ a ∈ Finset.Icc 1 n, length n a ≤ L) :
-- imply
  maxLength n ≤ L :=
-- proof
  Finset.sup_le h


/--
[maxLength_le_of_forall](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
public abbrev PierceExpansion.maxLength_le_of_forall := @_root_.maxLength_le_of_forall_path


/--
[exists_traj_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
@[path]
private lemma exists_traj_eq_zero_eq_path
  {n a : ℕ} :
-- imply
  ∃ i ≤ a + 1, traj n a i = 0 := by
-- proof
  apply PierceExpansion.exists_traj_eq_zero n a


/--
[exists_traj_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
public abbrev exists_traj_eq_zero_eq := @_root_.exists_traj_eq_zero_eq_path

/--
[exists_traj_eq_zero_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PierceExpansion.lean)
-/
@[path]
private lemma exists_traj_eq_zero_pos_eq_path
  {n a : ℕ} :
-- imply
  ∃ j ≥ 1, traj n a j = 0 := by
-- proof
  apply PierceExpansion.exists_traj_eq_zero_pos n a


-- created on 2026-10-20
-- updated on 2026-12-30