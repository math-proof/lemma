module
import all Theorem.Fin.SameDirection.of.Parallel
import all Def.v1.Atlas.Buildings.code.Building.Infinity.Sectors
import all Def.v1.Atlas.Buildings.code.Building.Infinity.AffineFunc
import all Def.v1.Atlas.Buildings.code.Building.Infinity.AffineFunc.Part2
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.Buildings.code.Building.Infinity.SectorParallelism
public import Theorem.Fin.SameDirection.of.Parallel
open ChamberComplex


public section

namespace AffineBuilding

/--
[sector_functional_strictly_positive_or_negative](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/Infinity/CorSectorParallelism.lean)
-/
theorem sector_functional_strictly_positive_or_negative
  {V : Type}
  [DecidableEq V]
  {b : Building V}
  {S : Sector b}
  {eta : Wall b}
-- given
  (heta_apt : eta.apartment = S.apartment) :
-- imply
  (∀ v ∈ S.vertices, 0 < eta.functional v) ∨ (∀ v ∈ S.vertices, eta.functional v < 0) := by
-- proof
  have hvanish : ∀ v ∈ eta.vertices, eta.functional v = 0 := eta.functional_vanishes
  have hds := eta.functional_definite_sign S (heta_apt ▸ rfl) eta.functional hvanish
  obtain h_base_le | h_le_base := hds
  · left
    have hbelow : BoundedBelowOn eta.functional S.vertices :=
      ⟨eta.functional S.baseVertex, fun z hz => h_base_le z hz⟩
    have hnot_above : ¬ BoundedAboveOn eta.functional S.vertices :=
      not_bounded_above_of_bounded_below_and_unbounded heta_apt hbelow
    obtain ⟨v₁, hv₁_mem, hv₁_pos⟩ := exists_vertex_above (M := 0) hnot_above
    let S' : Sector b :=
      ⟨S.apartment, S.apartment_mem, v₁,
        S.vertices_in_apartment v₁ hv₁_mem,
        S.vertices, S.vertices_in_apartment,
        hv₁_mem, S.nonempty⟩
    have hds' := eta.functional_definite_sign S' (heta_apt ▸ rfl) eta.functional hvanish
    have h_incr : ∀ v ∈ S'.vertices, eta.functional v₁ ≤ eta.functional v := by
      obtain h_incr' | h_decr' := hds'
      · exact h_incr'
      · exfalso; exact hnot_above ⟨eta.functional v₁, fun z hz => h_decr' z hz⟩
    intro v hv
    calc 0 < eta.functional v₁ := hv₁_pos
      _ ≤ eta.functional v := h_incr v hv
  · right
    have habove : BoundedAboveOn eta.functional S.vertices :=
      ⟨eta.functional S.baseVertex, fun z hz => h_le_base z hz⟩
    have hnot_below : ¬ BoundedBelowOn eta.functional S.vertices :=
      not_bounded_below_of_bounded_above_and_unbounded heta_apt habove
    obtain ⟨v₁, hv₁_mem, hv₁_neg⟩ := exists_vertex_below (M := 0) hnot_below
    let S' : Sector b :=
      ⟨S.apartment, S.apartment_mem, v₁,
        S.vertices_in_apartment v₁ hv₁_mem,
        S.vertices, S.vertices_in_apartment,
        hv₁_mem, S.nonempty⟩
    have hds' := eta.functional_definite_sign S' (heta_apt ▸ rfl) eta.functional hvanish
    have h_decr : ∀ v ∈ S'.vertices, eta.functional v ≤ eta.functional v₁ := by
      obtain h_incr' | h_decr' := hds'
      · exfalso; exact hnot_below ⟨eta.functional v₁, fun z hz => h_incr' z hz⟩
      · exact h_decr'
    intro v hv
    calc eta.functional v ≤ eta.functional v₁ := h_decr v hv
      _ < 0 := hv₁_neg

end AffineBuilding

namespace AffineBuilding

/--
[positive_half_apartment_canonical_side](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/Infinity/CorSectorParallelism.lean)
-/
theorem positive_half_apartment_canonical_side
  {V : Type}
  [DecidableEq V]
  {b : Building V}
  {S : Sector b}
  {eta : Wall b}
  {H : HalfApartment b}
-- given
  (heta_apt : eta.apartment = S.apartment)
  (hpos : IsPositiveHalfApartment S eta H) :
-- imply
  (H.vertices = eta.halfPos ∧ ∀ v ∈ S.vertices, 0 < eta.functional v) ∨ (H.vertices = eta.halfNeg ∧ ∀ v ∈ S.vertices, eta.functional v < 0) := by
-- proof
  obtain ⟨hwall, T, hT_sub, hT_in_H⟩ := hpos
  have hbase_in_S : T.baseVertex ∈ S.vertices := hT_sub.1 T.baseVertex_in_sector
  have hbase_in_H : T.baseVertex ∈ H.vertices :=
    hT_in_H T.baseVertex T.baseVertex_in_sector
  have hH_canon : H.vertices = eta.halfPos ∨ H.vertices = eta.halfNeg := by
    obtain h | h := H.is_canonical
    · left; rw [← hwall]; exact h
    · right; rw [← hwall]; exact h
  rcases sector_functional_strictly_positive_or_negative heta_apt with
    hall_pos | hall_neg
  ·
    left
    constructor
    ·
      have hbase_pos : 0 < eta.functional T.baseVertex := hall_pos _ hbase_in_S
      obtain h | h := hH_canon
      · exact h
      · exfalso
        have hbase_in_neg : T.baseVertex ∈ eta.halfNeg := h ▸ hbase_in_H
        linarith [eta.neg_nonpos T.baseVertex hbase_in_neg]
    · exact hall_pos
  ·
    right
    constructor
    ·
      have hbase_neg : eta.functional T.baseVertex < 0 := hall_neg _ hbase_in_S
      obtain h | h := hH_canon
      · exfalso
        have hbase_in_pos : T.baseVertex ∈ eta.halfPos := h ▸ hbase_in_H
        linarith [eta.pos_nonneg T.baseVertex hbase_in_pos]
      · exact h
    · exact hall_neg

end AffineBuilding

namespace AffineBuilding

/--
[positive_half_apartment_unique_vertices](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/Infinity/CorSectorParallelism.lean)
-/
theorem positive_half_apartment_unique_vertices
  {V : Type}
  [DecidableEq V]
  {b : Building V}
  {S : Sector b}
  {eta : Wall b}
  {H₁ H₂ : HalfApartment b}
-- given
  (heta_apt : eta.apartment = S.apartment)
  (hpos₁ : IsPositiveHalfApartment S eta H₁)
  (hpos₂ : IsPositiveHalfApartment S eta H₂) :
-- imply
  H₁.vertices = H₂.vertices := by
-- proof
  rcases positive_half_apartment_canonical_side heta_apt hpos₁ with
    ⟨h₁, hstrict₁⟩ | ⟨h₁, hstrict₁⟩ <;>
  rcases positive_half_apartment_canonical_side heta_apt hpos₂ with
    ⟨h₂, hstrict₂⟩ | ⟨h₂, hstrict₂⟩
  ·
    rw [h₁, h₂]
  ·
    exfalso
    obtain ⟨_, T₁, hT₁_sub, _⟩ := hpos₁
    have hbase_in_S : T₁.baseVertex ∈ S.vertices := hT₁_sub.1 T₁.baseVertex_in_sector
    linarith [hstrict₁ T₁.baseVertex hbase_in_S, hstrict₂ T₁.baseVertex hbase_in_S]
  ·
    exfalso
    obtain ⟨_, T₁, hT₁_sub, _⟩ := hpos₁
    have hbase_in_S : T₁.baseVertex ∈ S.vertices := hT₁_sub.1 T₁.baseVertex_in_sector
    linarith [hstrict₁ T₁.baseVertex hbase_in_S, hstrict₂ T₁.baseVertex hbase_in_S]
  ·
    rw [h₁, h₂]

end AffineBuilding

namespace AffineBuilding

/--
[parallel_sectors_positive_half_apartment_unique_vertices](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/Infinity/CorSectorParallelism.lean)
-/
theorem parallel_sectors_positive_half_apartment_unique_vertices
  {V : Type}
  [DecidableEq V]
  {b : Building V}
  {S₁ S₂ : Sector b}
  {eta : Wall b}
  {H₁ H₂ : HalfApartment b}
-- given
  (hpar : Sector.SameDirection b S₁ S₂)
  (heta_apt₁ : eta.apartment = S₁.apartment)
  (heta_apt₂ : eta.apartment = S₂.apartment)
  (hpos₁ : IsPositiveHalfApartment S₁ eta H₁)
  (hpos₂ : IsPositiveHalfApartment S₂ eta H₂) :
-- imply
  H₁.vertices = H₂.vertices := by
-- proof
  have hpos₁_for_S₂ : IsPositiveHalfApartment S₂ eta H₁ :=
    parallel_sectors_same_positive_half_apartment hpar heta_apt₁ heta_apt₂ hpos₁
  exact positive_half_apartment_unique_vertices heta_apt₂ hpos₁_for_S₂ hpos₂

end AffineBuilding


-- created on 2026-10-23
