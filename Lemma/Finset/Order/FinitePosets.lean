module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Order.FinitePosets
open MathlibExt.Combinatorics.Order.FinitePosets
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isAntichainCoverFin_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
@[path]
private lemma main
  [PartialOrder α]
  {C : Finset (Finset α)} :
-- imply
  IsAntichainCoverFin C ↔ (∀ s ∈ C, IsAntichain (· ≤ ·) (s : Set α)) ∧ ∀ a : α, ∃ s ∈ C, a ∈ s :=
-- proof
  Iff.rfl


/--
[isAntichainCoverFin_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
public abbrev MathlibExt.Combinatorics.Order.FinitePosets.isAntichainCoverFin_iff := @_root_.main


/--
[chainHeightOf_le_maxChainSize](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
@[path]
private lemma chainHeightOf_le_maxChainSize_path {α : Type*} [Fintype α]
  [PartialOrder α] (a : α) : chainHeightOf (α := α) a ≤ maxChainSize α := by
  classical
  have hsup : ((Finset.univ : Finset α).powerset).sup
    (fun s => if IsChain (· ≤ ·) (s : Set α) ∧ a ∈ (s : Set α) ∧
      ∀ b ∈ (s : Set α), b ≤ a then s.card else 0) ≤ maxChainSize α := by
    refine Finset.sup_le fun s _ => ?_
    change (if IsChain (· ≤ ·) (s : Set α) ∧ a ∈ (s : Set α) ∧
      ∀ b ∈ (s : Set α), b ≤ a then s.card else 0) ≤ _
    by_cases h : IsChain (· ≤ ·) (s : Set α) ∧ a ∈ (s : Set α) ∧
      ∀ b ∈ (s : Set α), b ≤ a
    · rw [ite_eq_left h]
      have hle : (if IsChain (· ≤ ·) (s : Set α) then s.card else 0) ≤ maxChainSize α :=
        Finset.le_sup (f := fun (t : Finset α) => if IsChain (· ≤ ·) (t : Set α) then t.card else 0)
          (Finset.mem_powerset.mpr (Finset.subset_univ s))
      rwa [ite_eq_left h.1] at hle
    · rw [ite_eq_right h]
      exact Nat.zero_le _
  exact hsup


/--
[chainHeightOf_le_maxChainSize](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
public abbrev MathlibExt.Combinatorics.Order.FinitePosets.chainHeightOf_le_maxChainSize := @_root_.chainHeightOf_le_maxChainSize_path


/--
[one_le_chainHeightOf](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
@[path]
private lemma one_le_chainHeightOf_path {α : Type*} [Fintype α]
  [PartialOrder α] (a : α) : 1 ≤ chainHeightOf (α := α) a := by
  classical
  have hmem : ({a} : Finset α) ∈ (Finset.univ : Finset α).powerset :=
    Finset.mem_powerset.mpr (Finset.subset_univ _)
  have hle : (if IsChain (· ≤ ·) (({a} : Finset α) : Set α) ∧ a ∈ (({a} : Finset α) : Set α) ∧
    ∀ b ∈ (({a} : Finset α) : Set α), b ≤ a then ({a} : Finset α).card else 0) ≤
    chainHeightOf (α := α) a :=
    Finset.le_sup (f := fun (t : Finset α) => if IsChain (· ≤ ·) (t : Set α) ∧ a ∈ (t : Set α) ∧
      ∀ b ∈ (t : Set α), b ≤ a then t.card else 0) hmem
  have hchain : IsChain (· ≤ ·) ((({a} : Finset α)) : Set α) := by
    rwa [Finset.coe_singleton]
  have hmem' : a ∈ ((({a} : Finset α)) : Set α) := by
    rw [Finset.coe_singleton]
    exact Set.mem_singleton a
  have hle' : ∀ b ∈ ((({a} : Finset α)) : Set α), b ≤ a := by
    intro b hb
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hb
    subst hb
    exact le_rfl
  rwa [ite_eq_left ⟨hchain, hmem', hle'⟩, Finset.card_singleton] at hle


/--
[one_le_chainHeightOf](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
public abbrev MathlibExt.Combinatorics.Order.FinitePosets.one_le_chainHeightOf := @_root_.one_le_chainHeightOf_path


/--
[exists_chain_card_chainHeightOf](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
@[path]
private lemma exists_chain_card_chainHeightOf_path {α : Type*} [Fintype α]
  [PartialOrder α] (a : α) : ∃ s : Finset α, IsChain (· ≤ ·) (s : Set α) ∧
    a ∈ (s : Set α) ∧ (∀ b ∈ (s : Set α), b ≤ a) ∧
    s.card = chainHeightOf (α := α) a := by
  classical
  obtain ⟨s, -, hseq⟩ := Finset.exists_mem_eq_sup ((Finset.univ : Finset α).powerset)
    (Finset.powerset_nonempty _)
    (fun t => if IsChain (· ≤ ·) (t : Set α) ∧ a ∈ (t : Set α) ∧
      ∀ b ∈ (t : Set α), b ≤ a then t.card else 0)
  by_cases hcon : IsChain (· ≤ ·) (s : Set α) ∧ a ∈ (s : Set α) ∧
    ∀ b ∈ (s : Set α), b ≤ a
  · have h2 : (if IsChain (· ≤ ·) (s : Set α) ∧ a ∈ (s : Set α) ∧
    ∀ b ∈ (s : Set α), b ≤ a then s.card else 0) = chainHeightOf (α := α) a :=
    hseq.symm
    rw [ite_eq_left hcon] at h2
    exact ⟨s, hcon.1, hcon.2.1, hcon.2.2, h2⟩
  · have h2 : (if IsChain (· ≤ ·) (s : Set α) ∧ a ∈ (s : Set α) ∧
    ∀ b ∈ (s : Set α), b ≤ a then s.card else 0) = chainHeightOf (α := α) a :=
    hseq.symm
    rw [ite_eq_right hcon] at h2
    have h1 : 1 ≤ chainHeightOf (α := α) a := one_le_chainHeightOf_path (α := α) a
    omega


/--
[exists_chain_card_chainHeightOf](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
public abbrev MathlibExt.Combinatorics.Order.FinitePosets.exists_chain_card_chainHeightOf := @_root_.exists_chain_card_chainHeightOf_path


/--
[levelSet_isAntichain](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
@[path]
private lemma levelSet_isAntichain_path {α : Type*} [Fintype α]
  [PartialOrder α] (i : ℕ) : IsAntichain (· ≤ ·)
    ((Finset.univ.filter fun a => chainHeightOf (α := α) a = i : Finset α) : Set α) := by
  classical
  intro x hx y hy hne
  change ¬ x ≤ y
  intro hle
  have hxi : chainHeightOf (α := α) x = i :=
    (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  have hyi : chainHeightOf (α := α) y = i :=
    (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
  obtain ⟨s, hs_chain, _, hs_le, hs_card⟩ := exists_chain_card_chainHeightOf_path (α := α) x
  have hy_not_mem : y ∉ s := by
    intro hyin
    have h1 : y ≤ x := hs_le y (Finset.mem_coe.mpr hyin)
    exact hne (le_antisymm hle h1)
  have ht_chain : IsChain (· ≤ ·) (((insert y s : Finset α)) : Set α) := by
    intro u hu v hv huv
    rw [Finset.coe_insert, Set.mem_insert_iff] at hu hv
    obtain rfl | hus := hu
    · rcases hv with rfl | hvs
      · exact Or.inl le_rfl
      · exact Or.inr (le_trans (hs_le v hvs) hle)
    · rcases hv with rfl | hvs
      · exact Or.inl (le_trans (hs_le u hus) hle)
      · exact hs_chain hus hvs huv
  have ht_mem : y ∈ (((insert y s : Finset α)) : Set α) := by
    rw [Finset.coe_insert]
    exact Set.mem_insert y _
  have ht_le : ∀ b ∈ (((insert y s : Finset α)) : Set α), b ≤ y := by
    intro b hb
    rw [Finset.coe_insert, Set.mem_insert_iff] at hb
    obtain rfl | hbs := hb
    · exact le_rfl
    · exact le_trans (hs_le b hbs) hle
  have ht_card : (insert y s : Finset α).card = i + 1 := by
    rw [Finset.card_insert_of_notMem hy_not_mem, hs_card, hxi]
  have hge : (insert y s : Finset α).card ≤ chainHeightOf (α := α) y := by
    have hmem : insert y s ∈ (Finset.univ : Finset α).powerset :=
      Finset.mem_powerset.mpr (Finset.subset_univ _)
    have hle2 : (if IsChain (· ≤ ·) (((insert y s : Finset α)) : Set α) ∧
      y ∈ (((insert y s : Finset α)) : Set α) ∧
      ∀ b ∈ (((insert y s : Finset α)) : Set α), b ≤ y then
      (insert y s : Finset α).card else 0) ≤ chainHeightOf (α := α) y :=
      Finset.le_sup (f := fun (t : Finset α) => if IsChain (· ≤ ·) (t : Set α) ∧ y ∈ (t : Set α) ∧
        ∀ b ∈ (t : Set α), b ≤ y then t.card else 0) hmem
    rwa [ite_eq_left ⟨ht_chain, ht_mem, ht_le⟩] at hle2
  omega


/--
[levelSet_isAntichain](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
public abbrev MathlibExt.Combinatorics.Order.FinitePosets.levelSet_isAntichain := @_root_.levelSet_isAntichain_path


/--
[mirskyCover_valid](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
@[path]
private lemma mirskyCover_valid_path {α : Type*} [Fintype α] [DecidableEq α]
  [PartialOrder α] : IsAntichainCoverFin (α := α) (mirskyCover (α := α)) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    have ht' : t ∈ (Finset.Icc 1 (maxChainSize α)).image
      (fun i => Finset.univ.filter fun a => chainHeightOf (α := α) a = i) := ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht'
    exact levelSet_isAntichain_path (α := α) i
  · intro a
    have hmem : a ∈ Finset.univ.filter
      (fun x => chainHeightOf (α := α) x = chainHeightOf (α := α) a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩
    have himg : (Finset.univ.filter
      (fun x => chainHeightOf (α := α) x = chainHeightOf (α := α) a)) ∈
      mirskyCover (α := α) := by
      change _ ∈ (Finset.Icc 1 (maxChainSize α)).image
        (fun i => Finset.univ.filter fun x => chainHeightOf (α := α) x = i)
      rw [Finset.mem_image]
      exact ⟨chainHeightOf (α := α) a,
        Finset.mem_Icc.mpr ⟨one_le_chainHeightOf_path (α := α) a,
          chainHeightOf_le_maxChainSize_path (α := α) a⟩,
        rfl⟩
    exact ⟨_, himg, hmem⟩


/--
[mirskyCover_valid](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
public abbrev MathlibExt.Combinatorics.Order.FinitePosets.mirskyCover_valid := @_root_.mirskyCover_valid_path


/--
[singletons_isAntichainCover](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
@[path]
private lemma singletons_isAntichainCover_path {α : Type*} [Fintype α] [DecidableEq α]
  [PartialOrder α] : IsAntichainCoverFin (α := α)
    ((Finset.univ : Finset α).image fun a => ({a} : Finset α)) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp ht
    show IsAntichain (· ≤ ·) ((({a} : Finset α)) : Set α)
    rwa [Finset.coe_singleton]
  · intro a
    exact ⟨{a}, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩,
      Finset.mem_singleton_self a⟩


/--
[singletons_isAntichainCover](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
public abbrev MathlibExt.Combinatorics.Order.FinitePosets.singletons_isAntichainCover := @_root_.singletons_isAntichainCover_path


/--
[chain_card_le_cover](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
@[path]
private lemma chain_card_le_cover_path {α : Type*} [PartialOrder α] (s : Finset α)
  (C : Finset (Finset α))
  (hs : IsChain (· ≤ ·) (s : Set α))
  (hC : IsAntichainCoverFin (α := α) C) : s.card ≤ C.card := by
  obtain ⟨hCanti, hCcov⟩ := hC
  have hex : ∀ x : α, ∃ A : Finset α,
    x ∈ (s : Set α) → A ∈ C ∧ x ∈ A := by
    intro x
    by_cases hx : x ∈ (s : Set α)
    · obtain ⟨A, hAC, hxA⟩ := hCcov x
      exact ⟨A, fun _ => ⟨hAC, hxA⟩⟩
    · exact ⟨∅, fun h => absurd h hx⟩
  choose f hf using hex
  refine Finset.card_le_card_of_injOn f
    (by intro x hx; exact Finset.mem_coe.mpr (hf x hx).1) ?_
  intro x hx y hy hxy
  by_contra hne
  have hcmp : x ≤ y ∨ y ≤ x := hs hx hy hne
  have hanti : IsAntichain (· ≤ ·) (((f x : Finset α)) : Set α) :=
    hCanti (f x) (hf x hx).1
  have hxm : x ∈ (((f x : Finset α)) : Set α) := Finset.mem_coe.mpr (hf x hx).2
  have hym : y ∈ (((f x : Finset α)) : Set α) := by
    rw [hxy]
    exact Finset.mem_coe.mpr (hf y hy).2
  obtain hle | hle := hcmp
  · exact hanti hxm hym hne hle
  · exact hanti hym hxm (Ne.symm hne) hle


/--
[chain_card_le_cover](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
public abbrev MathlibExt.Combinatorics.Order.FinitePosets.chain_card_le_cover := @_root_.chain_card_le_cover_path


/--
[minAntichainCoverSize_le_maxChainSize](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
@[path]
private lemma minAntichainCoverSize_le_maxChainSize_path {α : Type*} [Fintype α]
  [PartialOrder α] : minAntichainCoverSize α ≤ maxChainSize α := by
  classical
  have hCcard : (mirskyCover (α := α)).card ≤ maxChainSize α := by
    have h1 : ((Finset.Icc 1 (maxChainSize α)).image
      (fun i => Finset.univ.filter fun a => chainHeightOf (α := α) a = i)).card ≤
      (Finset.Icc 1 (maxChainSize α)).card := Finset.card_image_le
    have h2 : (Finset.Icc 1 (maxChainSize α)).card = maxChainSize α := by
      rw [Nat.card_Icc]
      exact Nat.add_sub_cancel _ _
    have hCeq : (mirskyCover (α := α)).card = ((Finset.Icc 1 (maxChainSize α)).image
      (fun i => Finset.univ.filter fun a => chainHeightOf (α := α) a = i)).card := rfl
    rw [hCeq]
    exact le_trans h1 (le_of_eq h2)
  have hCmem : mirskyCover (α := α) ∈ ((((Finset.univ.powerset).powerset :
    Finset (Finset (Finset α)))).filter fun C => IsAntichainCoverFin (α := α) C) := by
    rw [Finset.mem_filter]
    refine ⟨?_, mirskyCover_valid_path (α := α)⟩
    show mirskyCover (α := α) ∈
      (((Finset.univ.powerset).powerset : Finset (Finset (Finset α))))
    rw [Finset.mem_powerset]
    intro t ht
    have ht' : t ∈ (Finset.Icc 1 (maxChainSize α)).image
      (fun i => Finset.univ.filter fun a => chainHeightOf (α := α) a = i) := ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht'
    change (Finset.univ.filter (fun a => chainHeightOf (α := α) a = i)) ∈
      ((Finset.univ : Finset α).powerset)
    rw [Finset.mem_powerset]
    exact Finset.filter_subset _ _
  have hne : ((((Finset.univ.powerset).powerset :
    Finset (Finset (Finset α)))).filter fun C => IsAntichainCoverFin (α := α) C).Nonempty :=
    ⟨_, hCmem⟩
  have heq : minAntichainCoverSize α = ((((Finset.univ.powerset).powerset :
    Finset (Finset (Finset α)))).filter fun C => IsAntichainCoverFin (α := α) C).inf'
    hne (fun C => C.card) := dite_eq_left hne
  rw [heq]
  exact le_trans (Finset.inf'_le _ hCmem) hCcard


/--
[minAntichainCoverSize_le_maxChainSize](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
public abbrev MathlibExt.Combinatorics.Order.FinitePosets.minAntichainCoverSize_le_maxChainSize := @_root_.minAntichainCoverSize_le_maxChainSize_path


/--
[maxChainSize_le_minAntichainCoverSize](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
@[path]
private lemma maxChainSize_le_minAntichainCoverSize_path {α : Type*} [Fintype α]
  [PartialOrder α] : maxChainSize α ≤ minAntichainCoverSize α := by
  classical
  have hC₀ : IsAntichainCoverFin (α := α)
    ((Finset.univ : Finset α).image fun a => ({a} : Finset α)) :=
    singletons_isAntichainCover_path (α := α)
  have hC₀mem : ((Finset.univ : Finset α).image fun a => ({a} : Finset α)) ∈
    ((((Finset.univ.powerset).powerset : Finset (Finset (Finset α)))).filter
      fun C => IsAntichainCoverFin (α := α) C) := by
    rw [Finset.mem_filter]
    refine ⟨?_, hC₀⟩
    rw [Finset.mem_powerset]
    intro t ht
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp ht
    show (({a} : Finset α)) ∈ ((Finset.univ : Finset α).powerset)
    rw [Finset.mem_powerset]
    exact Finset.singleton_subset_iff.mpr (Finset.mem_univ a)
  have hne : ((((Finset.univ.powerset).powerset : Finset (Finset (Finset α)))).filter
    fun C => IsAntichainCoverFin (α := α) C).Nonempty := ⟨_, hC₀mem⟩
  have heq : minAntichainCoverSize α = ((((Finset.univ.powerset).powerset :
    Finset (Finset (Finset α)))).filter fun C => IsAntichainCoverFin (α := α) C).inf'
    hne (fun C => C.card) := dite_eq_left hne
  rw [heq]
  refine Finset.le_inf' hne _ fun C hC => ?_
  change maxChainSize α ≤ C.card
  obtain ⟨-, hC⟩ := Finset.mem_filter.mp hC
  obtain ⟨hCanti, hCcov⟩ := hC
  have hsup : ((Finset.univ : Finset α).powerset).sup
    (fun s => if IsChain (· ≤ ·) (s : Set α) then s.card else 0) ≤ C.card := by
    refine Finset.sup_le fun s _ => ?_
    change (if IsChain (· ≤ ·) (s : Set α) then s.card else 0) ≤ _
    by_cases hs : IsChain (· ≤ ·) (s : Set α)
    · rw [ite_eq_left hs]
      exact chain_card_le_cover_path (α := α) s C hs ⟨hCanti, hCcov⟩
    · rw [ite_eq_right hs]
      exact Nat.zero_le _
  exact hsup


/--
[maxChainSize_le_minAntichainCoverSize](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
public abbrev MathlibExt.Combinatorics.Order.FinitePosets.maxChainSize_le_minAntichainCoverSize := @_root_.maxChainSize_le_minAntichainCoverSize_path


/--
[card_le_maxChainSize](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
@[path]
private lemma card_le_maxChainSize_path
  [Fintype α] [PartialOrder α]
  {s : Finset α}
-- given
  (hs : IsChain (· ≤ ·) (s : Set α)) :
-- imply
  s.card ≤ maxChainSize α := by
-- proof
  classical
  have hle : (if IsChain (· ≤ ·) (s : Set α) then s.card else 0) ≤ maxChainSize α :=
    Finset.le_sup (f := fun (t : Finset α) => if IsChain (· ≤ ·) (t : Set α) then t.card else 0)
      (Finset.mem_powerset.mpr (Finset.subset_univ s))
  rwa [ite_eq_left hs] at hle


/--
[card_le_maxChainSize](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
public abbrev MathlibExt.Combinatorics.Order.FinitePosets.card_le_maxChainSize := @_root_.card_le_maxChainSize_path


/--
[exists_chain_card_eq_maxChainSize](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
@[path]
private lemma exists_chain_card_eq_maxChainSize_path
  [Fintype α] [PartialOrder α] :
-- imply
  ∃ s : Finset α, IsChain (· ≤ ·) (s : Set α) ∧ s.card = maxChainSize α := by
-- proof
  classical
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup ((Finset.univ : Finset α).powerset)
    (Finset.powerset_nonempty _) (fun t => if IsChain (· ≤ ·) (t : Set α) then t.card else 0)
  have h2 : (if IsChain (· ≤ ·) (s : Set α) then s.card else 0) = maxChainSize α := hs.symm
  by_cases hc : IsChain (· ≤ ·) (s : Set α)
  · rw [ite_eq_left hc] at h2
    exact ⟨s, hc, h2⟩
  · rw [ite_eq_right hc] at h2
    refine ⟨∅, ?_, by rw [Finset.card_empty, h2]⟩
    rwa [Finset.coe_empty]


/--
[exists_chain_card_eq_maxChainSize](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
public abbrev MathlibExt.Combinatorics.Order.FinitePosets.exists_chain_card_eq_maxChainSize := @_root_.exists_chain_card_eq_maxChainSize_path


/--
[minAntichainCoverSize_le_card](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
@[path]
private lemma minAntichainCoverSize_le_card_path
  [Fintype α] [PartialOrder α]
  {C : Finset (Finset α)}
-- given
  (hC : IsAntichainCoverFin C) :
-- imply
  minAntichainCoverSize α ≤ C.card := by
-- proof
  classical
  have hCmem : C ∈ ((((Finset.univ.powerset).powerset :
    Finset (Finset (Finset α)))).filter fun C => IsAntichainCoverFin (α := α) C) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun t _ =>
      Finset.mem_powerset.mpr (Finset.subset_univ t), hC⟩
  have hne : ((((Finset.univ.powerset).powerset :
    Finset (Finset (Finset α)))).filter fun C => IsAntichainCoverFin (α := α) C).Nonempty :=
    ⟨C, hCmem⟩
  have heq : minAntichainCoverSize α = ((((Finset.univ.powerset).powerset :
    Finset (Finset (Finset α)))).filter fun C => IsAntichainCoverFin (α := α) C).inf'
    hne (fun C => C.card) := dite_eq_left hne
  rw [heq]
  exact Finset.inf'_le _ hCmem


/--
[minAntichainCoverSize_le_card](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
public abbrev MathlibExt.Combinatorics.Order.FinitePosets.minAntichainCoverSize_le_card := @_root_.minAntichainCoverSize_le_card_path


/--
[exists_antichainCover_card_eq_minAntichainCoverSize](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
@[path]
private lemma exists_antichainCover_card_eq_minAntichainCoverSize_path
  [Fintype α] [PartialOrder α] :
-- imply
  ∃ C : Finset (Finset α), IsAntichainCoverFin C ∧ C.card = minAntichainCoverSize α := by
-- proof
  classical
  have hC₀mem : ((Finset.univ : Finset α).image fun a => ({a} : Finset α)) ∈
    ((((Finset.univ.powerset).powerset : Finset (Finset (Finset α)))).filter
      fun C => IsAntichainCoverFin (α := α) C) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun t _ =>
      Finset.mem_powerset.mpr (Finset.subset_univ t), singletons_isAntichainCover_path (α := α)⟩
  have hne : ((((Finset.univ.powerset).powerset : Finset (Finset (Finset α)))).filter
    fun C => IsAntichainCoverFin (α := α) C).Nonempty := ⟨_, hC₀mem⟩
  obtain ⟨C, hC, hCeq⟩ := Finset.exists_mem_eq_inf' hne (fun C => C.card)
  have heq : minAntichainCoverSize α = ((((Finset.univ.powerset).powerset :
    Finset (Finset (Finset α)))).filter fun C => IsAntichainCoverFin (α := α) C).inf'
    hne (fun C => C.card) := dite_eq_left hne
  exact ⟨C, (Finset.mem_filter.mp hC).2, by rw [heq, hCeq]⟩


/--
[exists_antichainCover_card_eq_minAntichainCoverSize](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
public abbrev MathlibExt.Combinatorics.Order.FinitePosets.exists_antichainCover_card_eq_minAntichainCoverSize := @_root_.exists_antichainCover_card_eq_minAntichainCoverSize_path


/--
[mirsky_dual_general](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
@[path]
private lemma mirsky_dual_general_path
  [Fintype α] [PartialOrder α] :
-- imply
  maxChainSize α = minAntichainCoverSize α := by
-- proof
  exact le_antisymm maxChainSize_le_minAntichainCoverSize_path
    minAntichainCoverSize_le_maxChainSize_path
set_option linter.unusedDecidableInType false in


/--
[mirsky_dual_general](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
public abbrev MathlibExt.Combinatorics.Order.FinitePosets.mirsky_dual_general := @_root_.mirsky_dual_general_path


/--
[mirsky_dual](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Order/FinitePosets.lean)
-/
@[path]
private lemma mirsky_dual_path
  [Fintype α] [DecidableEq α] [PartialOrder α] :
-- imply
  maxChainSize α = minAntichainCoverSize α :=
-- proof
  mirsky_dual_general_path


-- created on 2026-10-20
-- updated on 2026-12-30