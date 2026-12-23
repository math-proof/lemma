module
public import Initialize.Tactic.Attr.Basic
public import Def.Data.Set.Triplewise
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Set


/--
[Triplewise.eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Data/Set/Triplewise.lean)
-/
public abbrev Set.Triplewise.eq
  {r : α → α → α → Prop}
  {s : Set α}
  {x y z : α}
  (hs : s.TriplewiseOn r)
  (hx : x ∈ s)
  (hy : y ∈ s)
  (hz : z ∈ s)
  (h : ¬r x y z) :
  x = y ∨ y = z ∨ x = z := by
  by_contra hcon
  push Not at hcon
  exact h (hs hx hy hz hcon.1 hcon.2.1 hcon.2.2)

/--
[Triplewise.mono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Data/Set/Triplewise.lean)
-/
@[path]
private lemma main
  {r : α → α → α → Prop}
  {s t : Set α}
-- given
  (h : t ⊆ s)
  (h' : s.TriplewiseOn r) :
-- imply
  t.TriplewiseOn r :=
-- proof
  fun _ hx _ hy _ hz hxy hyz hxz ↦ h' (h hx) (h hy) (h hz) hxy hyz hxz

/--
[Triplewise.mono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Data/Set/Triplewise.lean)
-/
public abbrev Set.Triplewise.mono
  {r : α → α → α → Prop}
  {s t : Set α}
  (h : t ⊆ s)
  (hs : s.TriplewiseOn r) :
  t.TriplewiseOn r :=
  main h hs

/--
[Triplewise_univ_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Data/Set/Triplewise.lean)
-/
public abbrev Set.Triplewise_univ_iff
  {r : α → α → α → Prop} :
  (Set.univ : Set α).TriplewiseOn r ↔ _root_.Triplewise r := by
  simp [Set.TriplewiseOn, _root_.Triplewise]

/--
[triplewise_of_encard_lt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Data/Set/Triplewise.lean)
-/
public abbrev Set.triplewise_of_encard_lt
  {s : Set α}
  (r : α → α → α → Prop)
  (h : s.encard < 3) :
  s.TriplewiseOn r := by
  unfold Set.TriplewiseOn
  contrapose! h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, _⟩ := h
  trans encard {x, y, z}
  ·
    simp [Set.encard_insert_of_notMem, *]
    norm_num
  · exact encard_le_encard_of_injOn (by simp [MapsTo, hx, hy, hz]) (injOn_id _)

/--
[triplewise_empty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Data/Set/Triplewise.lean)
-/
public abbrev Set.triplewise_empty
  (r : α → α → α → Prop) :
  Set.TriplewiseOn ∅ r := by
  simp [Set.TriplewiseOn]

/--
[triplewise_singleton](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Data/Set/Triplewise.lean)
-/
public abbrev Set.triplewise_singleton
  {x : α}
  (r : α → α → α → Prop) :
  Set.TriplewiseOn {x} r := by
  apply Set.triplewise_of_encard_lt r
  simp

/--
[triplewise_pair](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Data/Set/Triplewise.lean)
-/
public abbrev Set.triplewise_pair
  {x y : α}
  (r : α → α → α → Prop) :
  Set.TriplewiseOn {x, y} r := by
  apply Set.triplewise_of_encard_lt r
  apply (encard_insert_le {y} x).trans_lt
  simp
  norm_num

/--
[triplewise_insert](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Data/Set/Triplewise.lean)
-/
public abbrev Set.triplewise_insert
  {r : α → α → α → Prop}
  {s : Set α}
  {x : α} :
  (insert x s).TriplewiseOn r ↔ s.TriplewiseOn r ∧
    ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z → r x y z ∧ r y x z ∧ r y z x := by
  refine ⟨fun hxs ↦ ?_, fun ⟨hs, hxs⟩ ↦ ?_⟩
  ·
    refine ⟨Set.Triplewise.mono (subset_insert x s) hxs, fun y hy z hz hxy hxz hyz ↦ ⟨?_, ?_, ?_⟩⟩
    · exact hxs (mem_insert x s) (mem_insert_of_mem x hy) (mem_insert_of_mem x hz) hxy hyz hxz
    · exact hxs (mem_insert_of_mem x hy) (mem_insert x s) (mem_insert_of_mem x hz) hxy.symm hxz hyz
    · exact hxs (mem_insert_of_mem x hy) (mem_insert_of_mem x hz) (mem_insert x s) hyz hxz.symm hxy.symm
  ·
    intro w hw y hy z hz hwy hyz hwz
    rw [mem_insert_iff] at hw hy hz
    obtain rfl | hw := hw
    ·
      refine (hxs y ?_ z ?_ hwy hwz hyz).1
      · simpa [hwy.symm] using hy
      · simpa [hwz.symm] using hz
    obtain rfl | hy := hy
    · exact (hxs w hw z (by simpa [hyz.symm] using hz) hwy.symm hyz hwz).2.1
    obtain rfl | hz := hz
    · exact (hxs w hw y hy hwz.symm hyz.symm hwy).2.2
    exact hs hw hy hz hwy hyz hwz

/--
[triplewise_insert_of_not_mem](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Data/Set/Triplewise.lean)
-/
public abbrev Set.triplewise_insert_of_not_mem
  {r : α → α → α → Prop}
  {s : Set α}
  {x : α}
  (hx : x ∉ s) :
  (insert x s).TriplewiseOn r ↔ s.TriplewiseOn r ∧
    ∀ y ∈ s, ∀ z ∈ s, y ≠ z → r x y z ∧ r y x z ∧ r y z x := by
  refine Set.triplewise_insert.trans <| and_congr_right' <| forall₄_congr ?_
  intro y hy z hz
  simp [(ne_of_mem_of_not_mem hy hx).symm, (ne_of_mem_of_not_mem hz hx).symm]

/--
[Triplewise.insert](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Data/Set/Triplewise.lean)
-/
public abbrev Set.Triplewise.insert
  {r : α → α → α → Prop}
  {s : Set α}
  {x : α}
  (hs : s.TriplewiseOn r)
  (h : ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z → r x y z ∧ r y x z ∧ r y z x) :
  (insert x s).TriplewiseOn r :=
  Set.triplewise_insert.mpr ⟨hs, h⟩

/--
[Triplewise.insert_of_not_mem](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Data/Set/Triplewise.lean)
-/
public abbrev Set.Triplewise.insert_of_not_mem
  {r : α → α → α → Prop}
  {s : Set α}
  {x : α}
  (hx : x ∉ s)
  (hs : s.TriplewiseOn r)
  (h : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → r x y z ∧ r y x z ∧ r y z x) :
  (s.insert x).TriplewiseOn r :=
  (Set.triplewise_insert_of_not_mem hx).mpr ⟨hs, h⟩

/--
[triplewise_set_pred_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Data/Set/Triplewise.lean)
-/
public abbrev Set.triplewise_set_pred_iff
  {S : Set α}
  {P : Set α → Prop} :
  S.TriplewiseOn (P {·, ·, ·}) ↔ ∀ T ⊆ S, T.ncard = 3 → P T := by
  constructor
  ·
    intro h T hT T_ncard
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := ncard_eq_three.mp T_ncard
    simp_rw [insert_subset_iff, singleton_subset_iff] at hT
    exact h hT.1 hT.2.1 hT.2.2 hxy hyz hxz
  ·
    intro h x hx y hy z hz hxy hyz hxz
    refine h _ ?_ (ncard_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩)
    simp [insert_subset_iff, hx, hy, hz]


-- created on 2026-10-20
-- updated on 2026-12-23
