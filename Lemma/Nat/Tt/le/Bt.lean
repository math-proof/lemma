module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.Buildings.code.BNPair.Generalized.TypePreserving
open GeneralizedBNPair
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[Tt_le_Bt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/BNPair/Generalized/TypePreserving.lean)
-/
@[path]
private lemma main
  [Fintype B_idx]
  [DecidableEq B_idx]
  [Group Gt]
  {M : CoxeterMatrix B_idx}
  {gbp : GeneralizedBNPair Gt M} :
-- imply
  gbp.Tt ≤ gbp.Bt := by
-- proof
  rw [gbp.Tt_eq]
  exact inf_le_left


/--
[Tt_le_Bt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/BNPair/Generalized/TypePreserving.lean)
-/
public abbrev GeneralizedBNPair.Tt_le_Bt := @_root_.main



/--
[Bt_decomp_from_Gt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/BNPair/Generalized/TypePreserving.lean)
-/
@[path]
private lemma Bt_decomp_from_Gt_path
  [Fintype B_idx]
  [DecidableEq B_idx]
  [Group Gt]
  {M : CoxeterMatrix B_idx}
  {gbp : GeneralizedBNPair Gt M} :
-- imply
  ∀ (x : Gt) (_ : x ∈ gbp.Bt), ∃ (t : Gt) (_ : t ∈ gbp.Tt) (g : Gt) (_ : g ∈ gbp.G) (_ : g ∈ gbp.Bt), x = t * g := by
-- proof
  intro x hx
  obtain ⟨t, ht, g, hg, hdecomp⟩ := gbp.Gt_decomp x
  refine ⟨t, ht, g, hg, ?_, hdecomp⟩
  have hg_eq : g = t⁻¹ * x := by
    have : t * g = x := hdecomp.symm
    rw [← this, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [hg_eq]
  exact gbp.Bt.mul_mem (gbp.Bt.inv_mem (gbp.Tt_le_Bt ht)) hx


/--
[Bt_decomp_from_Gt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/BNPair/Generalized/TypePreserving.lean)
-/
public abbrev GeneralizedBNPair.Bt_decomp_from_Gt := @_root_.Bt_decomp_from_Gt_path



/--
[TypePreservingImpliesGlobal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/BNPair/Generalized/TypePreserving.lean)
-/
@[path]
private lemma TypePreservingImpliesGlobal_path
  [Fintype B_idx]
  [DecidableEq B_idx]
  [Group Gt]
  {M : CoxeterMatrix B_idx}
  {gbp : GeneralizedBNPair Gt M}
  {g : Gt}
-- given
  (h : Gt)
  (hpres : gbp.PreservesTypesOnChamber g h) :
-- imply
  g ∈ gbp.G := by
-- proof


  obtain ⟨h', hh'G, hh'stab, hh'types⟩ :=
    gbp.strong_transitivity_for_types (h⁻¹ * g * h) hpres

  have hprod_in_G : h' * (h⁻¹ * g * h) ∈ gbp.G :=
    gbp.building_uniqueness_lemma _ hh'stab hh'types

  have hconj_in_G : h⁻¹ * g * h ∈ gbp.G := by
    have : h⁻¹ * g * h = h'⁻¹ * (h' * (h⁻¹ * g * h)) := by
      rw [← mul_assoc, inv_mul_cancel, one_mul]
    rw [this]
    exact gbp.G.mul_mem (gbp.G.inv_mem hh'G) hprod_in_G

  have hg_eq : g = h * (h⁻¹ * g * h) * h⁻¹ := by
    simp [mul_assoc, mul_inv_cancel]
  rw [hg_eq]
  exact gbp.G_normal.conj_mem _ hconj_in_G h


/--
[TypePreservingImpliesGlobal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/BNPair/Generalized/TypePreserving.lean)
-/
public abbrev GeneralizedBNPair.TypePreservingImpliesGlobal := @_root_.TypePreservingImpliesGlobal_path



/--
[LocalTypePreservingImpliesGlobal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/BNPair/Generalized/TypePreserving.lean)
-/
@[path]
private lemma LocalTypePreservingImpliesGlobal_path
  [Fintype B_idx]
  [DecidableEq B_idx]
  [Group Gt]
  {M : CoxeterMatrix B_idx}
  {gbp : GeneralizedBNPair Gt M}
  {g : Gt}
-- given
  (h : Gt)
  (hpres : gbp.PreservesTypesOnChamber g h) :
-- imply
  g ∈ gbp.G :=
-- proof
  TypePreservingImpliesGlobal_path h hpres


-- created on 2026-10-24
-- updated on 2026-12-30