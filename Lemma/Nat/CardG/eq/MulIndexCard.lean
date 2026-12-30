module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[card_eq_index_mul_card](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/Lagrange.lean)
-/
@[path]
private lemma main
  [Group G]
  [Fintype G]
  {H : Subgroup G} [Fintype H] :
-- imply
  Fintype.card G = H.index * Fintype.card H := by
-- proof
  have h := Subgroup.index_mul_card H
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, eq_comm] at h


/--
[card_eq_index_mul_card](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/Lagrange.lean)
-/
public abbrev Lagrange.card_eq_index_mul_card := @_root_.main



/--
[lagrange_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/Lagrange.lean)
-/
@[path]
private lemma lagrange_dvd_path
  [Group G]
  [Fintype G]
  {H : Subgroup G} [Fintype H] :
-- imply
  Fintype.card H ∣ Fintype.card G := by
-- proof
  have := H.card_subgroup_dvd_card
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this


/--
[lagrange_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/Lagrange.lean)
-/
public abbrev Lagrange.lagrange_dvd := @_root_.lagrange_dvd_path



/--
[lagrange_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/Lagrange.lean)
-/
@[path]
private lemma lagrange_theorem_path
  [Group G]
  [Fintype G]
  {H : Subgroup G} [Fintype H] :
-- imply
  Fintype.card H ∣ Fintype.card G := by
-- proof
  have := Subgroup.card_subgroup_dvd_card H
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this


/--
[lagrange_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/Lagrange.lean)
-/
public abbrev Lagrange.lagrange_theorem := @_root_.lagrange_theorem_path



/--
[counting_formula](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/Lagrange.lean)
-/
@[path]
private lemma counting_formula_path
  [Group G]
  [Fintype G]
  {H : Subgroup G} [Fintype H] :
-- imply
  Fintype.card G = Fintype.card H * H.index := by
-- proof
  have h := H.card_mul_index
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  omega


-- created on 2026-10-24
-- updated on 2026-12-30