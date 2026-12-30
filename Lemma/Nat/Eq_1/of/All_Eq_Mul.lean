module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraNotes.code.GroupHomomorphisms
open GroupHomomorphisms
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[mul_preserving_map_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GroupHomomorphisms.lean)
-/
@[path]
private lemma main
  [Group G]
  [Group G']
  {f : G → G'}
-- given
  (hf : ∀ a b : G, f (a * b) = f a * f b) :
-- imply
  f 1 = 1 := by
-- proof
  apply mul_left_cancel
  calc
    _ = f (1 * 1) := (hf 1 1).symm
    _ = f 1 := by rw [mul_one]
    _ = f 1 * 1 := (mul_one _).symm


/--
[mul_preserving_map_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GroupHomomorphisms.lean)
-/
public abbrev GroupHomomorphisms.mul_preserving_map_one := @_root_.main



/--
[mul_preserving_map_inv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GroupHomomorphisms.lean)
-/
@[path]
private lemma mul_preserving_map_inv_path
  [Group G]
  [Group G']
  {f : G → G'}
  {a : G}
-- given
  (hf : ∀ a b : G, f (a * b) = f a * f b) :
-- imply
  f a⁻¹ = (f a)⁻¹ := by
-- proof
  have hone : f 1 = 1 := main (f := f) hf
  apply mul_left_cancel
  calc
    _ = f (a * a⁻¹) := (hf a a⁻¹).symm
    _ = f 1 := by rw [mul_inv_cancel]
    _ = 1 := hone
    _ = f a * (f a)⁻¹ := (mul_inv_cancel _).symm


/--
[mul_preserving_map_inv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GroupHomomorphisms.lean)
-/
public abbrev GroupHomomorphisms.mul_preserving_map_inv := @_root_.mul_preserving_map_inv_path



/--
[mul_preserving_map_properties](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GroupHomomorphisms.lean)
-/
@[path]
private lemma mul_preserving_map_properties_path
  [Group G]
  [Group G']
  {f : G → G'}
-- given
  (hf : ∀ a b : G, f (a * b) = f a * f b) :
-- imply
  f 1 = 1 ∧ ∀ a : G, f a⁻¹ = (f a)⁻¹ :=
-- proof
  ⟨main (f := f) hf, fun a => mul_preserving_map_inv_path (f := f) (a := a) hf⟩


/--
[mul_preserving_map_properties](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GroupHomomorphisms.lean)
-/
public abbrev GroupHomomorphisms.mul_preserving_map_properties := @_root_.mul_preserving_map_properties_path



/--
[card_eq_card_ker_mul_card_range](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GroupHomomorphisms.lean)
-/
@[path]
private lemma card_eq_card_ker_mul_card_range_path
  [Group G]
  [Group G']
  [Fintype G]
  [Fintype G']
  {f : G →* G'} [Fintype f.ker] [Fintype f.range] :
-- imply
  Fintype.card G = Fintype.card f.ker * Fintype.card f.range := by
-- proof
  classical
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  rw [h, mul_comm]
  congr 1
  exact Fintype.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv


-- created on 2026-10-24
-- updated on 2026-12-30