module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.Partition.Overpartition
open Nat
open Overpartition
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isOverlined_full](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Overpartition.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {p : Partition n}
  {a : ℕ} :
-- imply
  (full p).IsOverlined a ↔ a ∈ p.parts := by
-- proof
  simp [IsOverlined, full, Multiset.mem_toFinset]


/--
[isOverlined_full](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Overpartition.lean)
-/
public abbrev Nat.Overpartition.isOverlined_full := @_root_.main


/--
[overlines_eq_empty_of_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Overpartition.lean)
-/
@[path]
private lemma overlines_eq_empty_of_zero_path
  {O : Overpartition 0} :
-- imply
  O.overlines = ∅ := by
-- proof
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have h := O.overlines_subset ha
  rw [Partition.partition_zero_parts] at h
  simp at h


/--
[overlines_eq_empty_of_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Overpartition.lean)
-/
public abbrev Nat.Overpartition.overlines_eq_empty_of_zero := @_root_.overlines_eq_empty_of_zero_path


/--
[eq_of_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Overpartition.lean)
-/
@[path]
private lemma eq_of_zero_path
  {O₁ O₂ : Overpartition 0} :
-- imply
  O₁ = O₂ := by
-- proof
  apply Overpartition.ext
  · exact Subsingleton.elim _ _
  · rw [overlines_eq_empty_of_zero_path (O := O₁), overlines_eq_empty_of_zero_path (O := O₂)]


/--
[eq_of_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Overpartition.lean)
-/
public abbrev Nat.Overpartition.eq_of_zero := @_root_.eq_of_zero_path


/--
[isOverlined_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Overpartition.lean)
-/
@[path]
private lemma isOverlined_iff_path
  {n : ℕ}
  {O : Overpartition n}
  {a : ℕ} :
-- imply
  O.IsOverlined a ↔ a ∈ O.overlines :=
-- proof
  Iff.rfl


/--
[isOverlined_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Overpartition.lean)
-/
public abbrev isOverlined_iff := @_root_.isOverlined_iff_path


/--
[isOverlined_mem_parts](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Overpartition.lean)
-/
@[path]
private lemma isOverlined_mem_parts_path
  {n : ℕ}
  {O : Overpartition n}
  {a : ℕ}
-- given
  (h : O.IsOverlined a) :
-- imply
  a ∈ O.toPartition.parts :=
-- proof
  Multiset.mem_toFinset.mp (O.overlines_subset h)


/--
[isOverlined_mem_parts](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Overpartition.lean)
-/
public abbrev Nat.Overpartition.isOverlined_mem_parts := @_root_.isOverlined_mem_parts_path


/--
[isOverlined_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Overpartition.lean)
-/
@[path]
private lemma isOverlined_pos_path
  {n : ℕ}
  {O : Overpartition n}
  {a : ℕ}
-- given
  (h : O.IsOverlined a) :
-- imply
  0 < a :=
-- proof
  O.toPartition.parts_pos (isOverlined_mem_parts_path h)


/--
[isOverlined_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Overpartition.lean)
-/
public abbrev Nat.Overpartition.isOverlined_pos := @_root_.isOverlined_pos_path


/--
[ofPartition_toPartition](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Overpartition.lean)
-/
@[path]
private lemma ofPartition_toPartition_path
  {n : ℕ}
  {p : Partition n} :
-- imply
  (ofPartition p).toPartition = p :=
-- proof
  rfl


/--
[ofPartition_toPartition](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Overpartition.lean)
-/
public abbrev Nat.Overpartition.ofPartition_toPartition := @_root_.ofPartition_toPartition_path


/--
[ofPartition_overlines](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Overpartition.lean)
-/
@[path]
private lemma ofPartition_overlines_path
  {n : ℕ}
  {p : Partition n} :
-- imply
  (ofPartition p).overlines = ∅ :=
-- proof
  rfl


/--
[ofPartition_overlines](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Overpartition.lean)
-/
public abbrev Nat.Overpartition.ofPartition_overlines := @_root_.ofPartition_overlines_path


/--
[not_isOverlined_ofPartition](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Overpartition.lean)
-/
@[path]
private lemma not_isOverlined_ofPartition_path
  {n : ℕ}
  {p : Partition n}
  {a : ℕ} :
-- imply
  ¬ (ofPartition p).IsOverlined a := by
-- proof
  simp [IsOverlined, ofPartition]


/--
[not_isOverlined_ofPartition](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Overpartition.lean)
-/
public abbrev Nat.Overpartition.not_isOverlined_ofPartition := @_root_.not_isOverlined_ofPartition_path


/--
[full_toPartition](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Overpartition.lean)
-/
@[path]
private lemma full_toPartition_path
  {n : ℕ}
  {p : Partition n} :
-- imply
  (full p).toPartition = p :=
-- proof
  rfl


/--
[full_toPartition](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Overpartition.lean)
-/
public abbrev Nat.Overpartition.full_toPartition := @_root_.full_toPartition_path


/--
[full_overlines](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Overpartition.lean)
-/
@[path]
private lemma full_overlines_path
  {n : ℕ}
  {p : Partition n} :
-- imply
  (full p).overlines = p.parts.toFinset :=
-- proof
  rfl


-- created on 2026-10-20
-- updated on 2026-12-30