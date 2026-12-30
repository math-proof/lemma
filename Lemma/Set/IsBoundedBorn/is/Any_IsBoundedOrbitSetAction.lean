module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.Buildings.code.Building.PropositionRetractionProperties
open Set PropositionRetractionProperties
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[boundedSubsets_iff_exists_orbit_bounded](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/PropositionRetractionProperties.lean)
-/
@[path]
private lemma main
  [Group Gt]
  {M : CoxeterMatrix B_idx}
  {ctx : BuildingGroupContext Gt B_idx M}
  {E : Set Gt} :
-- imply
  ctx.born.isBounded E ↔ ∃ x : ctx.X, Bornology.IsBounded (orbitSet ctx.action E x) := by
-- proof
  constructor
  ·
    intro hE
    obtain ⟨x⟩ := ctx.nonempty
    exact ⟨x, (BoundedSubsetsEquivalence ctx E).1 hE x⟩
  ·
    intro ⟨x, hx⟩
    exact (BoundedSubsetsEquivalence ctx E).2.2
      (fun Y hY => (BoundedSubsetsEquivalence ctx E).2.1 ⟨x, hx⟩ Y hY)


/--
[boundedSubsets_iff_exists_orbit_bounded](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/PropositionRetractionProperties.lean)
-/
public abbrev PropositionRetractionProperties.boundedSubsets_iff_exists_orbit_bounded := @_root_.main


/--
[boundedSubsets_iff_forall_action_bounded](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/PropositionRetractionProperties.lean)
-/
@[path]
private lemma boundedSubsets_iff_forall_action_bounded_path
  [Group Gt]
  {M : CoxeterMatrix B_idx}
  {ctx : BuildingGroupContext Gt B_idx M}
  {E : Set Gt} :
-- imply
  ctx.born.isBounded E ↔ (∀ Y : Set ctx.X, Bornology.IsBounded Y → Bornology.IsBounded (actionOnSet ctx.action E Y)) := by
-- proof
  constructor
  ·
    intro hE Y hY
    have h12 := (BoundedSubsetsEquivalence ctx E).1 hE
    obtain ⟨x⟩ := ctx.nonempty
    exact (BoundedSubsetsEquivalence ctx E).2.1 ⟨x, h12 x⟩ Y hY
  ·
    exact (BoundedSubsetsEquivalence ctx E).2.2


/--
[boundedSubsets_iff_forall_action_bounded](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/PropositionRetractionProperties.lean)
-/
public abbrev PropositionRetractionProperties.boundedSubsets_iff_forall_action_bounded := @_root_.boundedSubsets_iff_forall_action_bounded_path


/--
[exists_orbit_bounded_iff_forall_action_bounded](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/PropositionRetractionProperties.lean)
-/
@[path]
private lemma exists_orbit_bounded_iff_forall_action_bounded_path
  [Group Gt]
  {M : CoxeterMatrix B_idx}
  {ctx : BuildingGroupContext Gt B_idx M}
  {E : Set Gt} :
-- imply
  (∃ x : ctx.X, Bornology.IsBounded (orbitSet ctx.action E x)) ↔ (∀ Y : Set ctx.X, Bornology.IsBounded Y → Bornology.IsBounded (actionOnSet ctx.action E Y)) := by
-- proof
  constructor
  ·
    exact (BoundedSubsetsEquivalence ctx E).2.1
  ·
    intro h_all
    obtain ⟨x₀⟩ := ctx.nonempty
    exact ⟨x₀, by rw [← actionOnSet_singleton]; exact h_all {x₀} Bornology.isBounded_singleton⟩


/--
[exists_orbit_bounded_iff_forall_action_bounded](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/PropositionRetractionProperties.lean)
-/
public abbrev PropositionRetractionProperties.exists_orbit_bounded_iff_forall_action_bounded := @_root_.exists_orbit_bounded_iff_forall_action_bounded_path


/--
[stabilizer_born_bounded_iff_orbit_bounded](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/PropositionRetractionProperties.lean)
-/
@[path]
private lemma stabilizer_born_bounded_iff_orbit_bounded_path
  [Group Gt]
  {M : CoxeterMatrix B_idx}
  {ctx : BuildingGroupContext Gt B_idx M}
  {x : ctx.X} :
-- imply
  ctx.born.isBounded (pointStabilizer ctx.action x : Set Gt) ↔ Bornology.IsBounded (orbitSet ctx.action (pointStabilizer ctx.action x : Set Gt) x) := by
-- proof
  constructor
  · intro h
    exact born_bounded_orbit_bounded ctx _ h x
  · intro h
    exact orbit_bounded_born_bounded ctx _ ⟨x, h⟩


/--
[stabilizer_born_bounded_iff_orbit_bounded](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/PropositionRetractionProperties.lean)
-/
public abbrev PropositionRetractionProperties.stabilizer_born_bounded_iff_orbit_bounded := @_root_.stabilizer_born_bounded_iff_orbit_bounded_path


/--
[boundedSubsets_G_iff_orbit_bounded](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/PropositionRetractionProperties.lean)
-/
@[path]
private lemma boundedSubsets_G_iff_orbit_bounded_path
  [Group Gt]
  {M : CoxeterMatrix B_idx}
  {ctx : BuildingGroupContext Gt B_idx M}
  {E : Set Gt}
-- given
  (hE_in_G : E ⊆ (ctx.gbnpair.G : Set Gt)) :
-- imply
  ctx.born.isBounded E ↔ ∃ x : ctx.X, Bornology.IsBounded (orbitSet ctx.action E x) :=
-- proof
  main ctx E


-- created on 2026-10-23
-- updated on 2026-12-30