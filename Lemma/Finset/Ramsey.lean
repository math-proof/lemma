module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Ramsey
open scoped BigOperators
open MathlibExt.Combinatorics.Ramsey
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[sum_update_decr](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Ramsey.lean)
-/
@[path]
private lemma main {r : ℕ} (t : Fin r → ℕ) (i₀ : Fin r)
  (hpos : 1 ≤ t i₀) :
  (∑ i, Function.update t i₀ (t i₀ - 1) i) + 1 = ∑ i, t i := by
  classical
  have hmem : i₀ ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ i₀
  have h1 : t i₀ + ∑ x ∈ (Finset.univ.erase i₀ : Finset (Fin r)), t x =
    ∑ x ∈ (Finset.univ : Finset (Fin r)), t x :=
    Finset.add_sum_erase Finset.univ t hmem
  have h2 : Function.update t i₀ (t i₀ - 1) i₀ +
    ∑ x ∈ (Finset.univ.erase i₀ : Finset (Fin r)), Function.update t i₀ (t i₀ - 1) x =
    ∑ x ∈ (Finset.univ : Finset (Fin r)), Function.update t i₀ (t i₀ - 1) x :=
    Finset.add_sum_erase Finset.univ _ hmem
  have herase : ∑ x ∈ (Finset.univ.erase i₀ : Finset (Fin r)), Function.update t i₀ (t i₀ - 1) x =
    ∑ x ∈ (Finset.univ.erase i₀ : Finset (Fin r)), t x := by
    apply Finset.sum_congr rfl
    intro x hx
    have hne : x ≠ i₀ := (Finset.mem_erase.mp hx).1
    exact Function.update_of_ne hne _ _
  have hself : Function.update t i₀ (t i₀ - 1) i₀ = t i₀ - 1 :=
    Function.update_self i₀ _ _
  omega


/--
[sum_update_decr](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Ramsey.lean)
-/
public abbrev MathlibExt.Combinatorics.Ramsey.sum_update_decr := @_root_.main


/--
[exists_large_fiber](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Ramsey.lean)
-/
@[path]
private lemma exists_large_fiber_path {r : ℕ} (hr : 0 < r)
  (c n : Fin r → ℕ) (hsum : ∑ i, c i = ∑ i, n i) :
  ∃ i, n i ≤ c i := by
  by_contra h
  have hlt : ∀ i, c i < n i := by
    intro i
    by_contra hcon
    exact h ⟨i, by omega⟩
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin r)), c i + 1 ≤ n i := by
    intro i _
    have hi := hlt i
    omega
  have hsumle : ∑ i, (c i + 1) ≤ ∑ i, n i :=
    Finset.sum_le_sum hle
  have hadd : ∑ i, (c i + 1) = ∑ i, c i + r := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.nsmul_eq_mul, Nat.mul_one]
  omega


/--
[exists_large_fiber](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Ramsey.lean)
-/
public abbrev MathlibExt.Combinatorics.Ramsey.exists_large_fiber := @_root_.exists_large_fiber_path


/--
[fiber_card_sum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Ramsey.lean)
-/
@[path]
private lemma fiber_card_sum_path {N r : ℕ} (v : Fin N) (φ : Finset (Fin N) → Fin r) :
  (∑ i, (((Finset.univ.erase v).filter (fun w => φ {v, w} = i)).card)) =
    (Finset.univ.erase v).card := by
  have h : Set.MapsTo (fun w : Fin N => φ {v, w}) ↑(Finset.univ.erase v)
    ↑(Finset.univ : Finset (Fin r)) := by
    intro w hw
    exact Finset.mem_univ _
  have hh := Finset.card_eq_sum_card_fiberwise (f := (fun w : Fin N => φ {v, w}))
    (s := Finset.univ.erase v) (t := Finset.univ) h
  simpa using hh.symm


/--
[fiber_card_sum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Ramsey.lean)
-/
public abbrev MathlibExt.Combinatorics.Ramsey.fiber_card_sum := @_root_.fiber_card_sum_path


/--
[erase_card_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Ramsey.lean)
-/
@[path]
private lemma erase_card_eq_path {N : ℕ} (v : Fin N) :
  (Finset.univ.erase v).card = N - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]


/--
[erase_card_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Ramsey.lean)
-/
public abbrev MathlibExt.Combinatorics.Ramsey.erase_card_eq := @_root_.erase_card_eq_path


/--
[exists_map_preimage_powersetCard](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Ramsey.lean)
-/
@[path]
private lemma exists_map_preimage_powersetCard_path {α β : Type*}
  (e : α ↪ β) (S' : Finset α) (T : Finset β)
  (hT : T ∈ (S'.map e).powersetCard 2) :
  ∃ U ∈ S'.powersetCard 2, U.map e = T := by
  classical
  rw [Finset.mem_powersetCard] at hT
  obtain ⟨hsub, hcard⟩ := hT
  let U : Finset α := S'.filter (fun j => e j ∈ T)
  have hmap : U.map e = T := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_map] at hx
      obtain ⟨a, haU, rfl⟩ := hx
      rwa [Finset.mem_filter] at haU
    · intro hx
      have hxmap : x ∈ S'.map e := hsub hx
      rw [Finset.mem_map] at hxmap
      obtain ⟨a, haS, rfl⟩ := hxmap
      rw [Finset.mem_map]
      refine ⟨a, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨haS, hx⟩
  have hUcard : U.card = 2 := by
    have h1 : U.card = (U.map e).card := (Finset.card_map e).symm
    rwa [hmap, hcard] at h1
  have hUmem : U ∈ S'.powersetCard 2 := by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.filter_subset _ _, hUcard⟩
  exact ⟨U, hUmem, hmap⟩


/--
[exists_map_preimage_powersetCard](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Ramsey.lean)
-/
public abbrev MathlibExt.Combinatorics.Ramsey.exists_map_preimage_powersetCard := @_root_.exists_map_preimage_powersetCard_path


/--
[insert_mono_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Ramsey.lean)
-/
@[path]
private lemma insert_mono_two_path {N r : ℕ} (v : Fin N) (S : Finset (Fin N))
  (φ : Finset (Fin N) → Fin r) (i : Fin r)
  (hSmono : ∀ T ∈ S.powersetCard 2, φ T = i)
  (hstar : ∀ w ∈ S, φ {v, w} = i) :
  ∀ T ∈ (insert v S).powersetCard 2, φ T = i := by
  intro T hT
  rw [Finset.mem_powersetCard] at hT
  obtain ⟨hsub, hcard⟩ := hT
  by_cases hv : v ∈ T
  · -- v ∈ T: T = {v, w} for w ∈ S
    have hcard1 : (T.erase v).card = 1 := by
      rw [Finset.card_erase_of_mem hv, hcard]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
    have hwmem : w ∈ T.erase v := by
      rw [hw]
      exact Finset.mem_singleton.mpr rfl
    have hwT : w ∈ T := Finset.mem_of_mem_erase hwmem
    have hwne : w ≠ v := (Finset.mem_erase.mp hwmem).1
    have hwIns : w ∈ insert v S := hsub hwT
    rw [Finset.mem_insert] at hwIns
    obtain rfl | hwS := hwIns
    · exact absurd rfl hwne
    · have hTeq : T = {v, w} := by
      have hins : insert v (T.erase v) = T := Finset.insert_erase hv
      rwa [hw] at hins
      rw [hTeq]
      exact hstar w hwS
  · -- v ∉ T: T ⊆ S
    have hsubS : T ⊆ S := by
      intro x hxT
      have hxIns : x ∈ insert v S := hsub hxT
      rw [Finset.mem_insert] at hxIns
      obtain rfl | hxS := hxIns
      · exact absurd hxT hv
      · exact hxS
    have hTmem : T ∈ S.powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      exact ⟨hsubS, hcard⟩
    exact hSmono T hTmem


/--
[insert_mono_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Ramsey.lean)
-/
public abbrev MathlibExt.Combinatorics.Ramsey.insert_mono_two := @_root_.insert_mono_two_path


/--
[zero_vacuous](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Ramsey.lean)
-/
@[path]
private lemma zero_vacuous_path (φ : Finset (Fin 0) → Fin 1) (i₀ : Fin 1) :
  ∀ T ∈ (∅ : Finset (Fin 0)).powersetCard 2, φ T = i₀ := by
  intro T hT
  rw [Finset.mem_powersetCard] at hT
  obtain ⟨hsub, hcard⟩ := hT
  have hempty : T = ∅ := Finset.subset_empty.mp hsub
  subst hempty
  simp [Finset.card_empty] at hcard


/--
[zero_vacuous](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Ramsey.lean)
-/
public abbrev MathlibExt.Combinatorics.Ramsey.zero_vacuous := @_root_.zero_vacuous_path


/--
[ramsey_aux](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Ramsey.lean)
-/
@[path]
private lemma ramsey_aux_path {r : ℕ} (hr : 0 < r) (t : Fin r → ℕ) :
  RamseyProp r t := by
  suffices h : ∀ s, ∀ u : Fin r → ℕ, (∑ i, u i) = s → RamseyProp r u from
    h _ t rfl
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro u hsum
    by_cases h0 : ∃ i, u i = 0
    · obtain ⟨i₀, hi₀⟩ := h0
      exact ⟨0, fun φ => ⟨i₀, ∅, by simp [hi₀], fun T hT => by
        rw [Finset.mem_powersetCard] at hT
        obtain ⟨hsub, hcard⟩ := hT
        rw [Finset.subset_empty.mp hsub, Finset.card_empty] at hcard
        omega⟩⟩
    · push Not at h0
      classical
      have h1 : ∀ i, 1 ≤ u i := fun i => Nat.one_le_iff_ne_zero.mpr (h0 i)
      have i₀ : Fin r := ⟨0, hr⟩
      have hs1 : 1 ≤ s := by
        have hle : u i₀ ≤ ∑ i, u i := by
          have h := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀) (f := u)
          simpa using h
        have h1i := h1 i₀
        omega
      have hdec : ∀ i, (∑ j, Function.update u i (u i - 1) j) = s - 1 := by
        intro i
        have h := main u i (h1 i)
        omega
      have hex : ∀ i : Fin r, ∃ N : ℕ, ∀ φ : Finset (Fin N) → Fin r,
        ∃ j, ∃ S : Finset (Fin N), S.card = (Function.update u i (u i - 1)) j ∧
          ∀ T ∈ S.powersetCard 2, φ T = j := by
        intro i
        have hlt : s - 1 < s := by omega
        have h := ih (s - 1) hlt (Function.update u i (u i - 1)) (hdec i)
        obtain ⟨N, hN⟩ := h
        exact ⟨N, hN⟩
      let Nf : Fin r → ℕ := fun i => Classical.choose (hex i)
      have hNf : ∀ i, ∀ φ : Finset (Fin (Nf i)) → Fin r,
        ∃ j, ∃ S : Finset (Fin (Nf i)),
          S.card = (Function.update u i (u i - 1)) j ∧
            ∀ T ∈ S.powersetCard 2, φ T = j :=
        fun i => Classical.choose_spec (hex i)
      refine ⟨(∑ i, Nf i) + 1, ?_⟩
      set N := (∑ i, Nf i) + 1 with hNdef
      intro φ
      have hNpos : 0 < N := by omega
      set v : Fin N := ⟨0, hNpos⟩ with hvdef
      have hsum : (∑ i, (((Finset.univ.erase v).filter (fun w => φ {v, w} = i)).card))
        = ∑ i, Nf i := by
        rw [fiber_card_sum_path, erase_card_eq_path]
        omega
      obtain ⟨i, hi⟩ := exists_large_fiber_path hr
        (fun i => (((Finset.univ.erase v).filter (fun w => φ {v, w} = i)).card)) Nf hsum
      set X := (Finset.univ.erase v).filter (fun w => φ {v, w} = i) with hXdef
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hi
      have hTcard' : Fintype.card T = Nf i := by
        rw [Fintype.card_coe, hTcard]
      set e : Fin (Nf i) ↪o Fin N := Finset.orderEmbOfFin T hTcard with hedef
      have he_mem : ∀ j, e j ∈ T := fun j => Finset.orderEmbOfFin_mem T hTcard j
      have he_inj : Function.Injective e := e.injective
      set φ' : Finset (Fin (Nf i)) → Fin r := fun U => φ (U.map e.toEmbedding) with hφdef
      obtain ⟨j, S', hScard, hSmono⟩ := hNf i φ'
      set S : Finset (Fin N) := S'.map e.toEmbedding with hSdef
      have hScard' : S.card = S'.card := Finset.card_map e.toEmbedding
      have hST : ∀ y ∈ S, y ∈ T := by
        intro y hy
        rw [hSdef, Finset.mem_map] at hy
        obtain ⟨j', _, rfl⟩ := hy
        exact he_mem j'
      have hSX : ∀ y ∈ S, y ∈ X := fun y hy => hTsub (hST y hy)
      have hmono : ∀ T ∈ S.powersetCard 2, φ T = j := by
        intro T hT
        obtain ⟨U, hU, hUT⟩ := exists_map_preimage_powersetCard_path e.toEmbedding S' T hT
        have : φ' U = j := hSmono U hU
        rw [hφdef] at this
        simp only at this
        rwa [hUT] at this
      by_cases hji : j = i
      · rw [hji] at hScard hmono
        have hcard_eq : S.card = u i - 1 := by
          rw [hScard', hScard]
          exact Function.update_self i (u i - 1) u
        have hvS : v ∉ S := by
          intro hv
          have h2 : v ∈ (Finset.univ.erase v).filter (fun w => φ {v, w} = i) :=
            hSX v hv
          exact Finset.notMem_erase v Finset.univ (Finset.mem_filter.mp h2).1
        refine ⟨i, insert v S, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hvS, hcard_eq]
          have := h1 i
          omega
        · apply insert_mono_two_path v S φ i hmono
          intro w hw
          have h2 : w ∈ (Finset.univ.erase v).filter (fun w => φ {v, w} = i) :=
            hSX w hw
          exact (Finset.mem_filter.mp h2).2
      · refine ⟨j, S, ?_, hmono⟩
        rw [hScard', hScard]
        exact Function.update_of_ne hji _ _


/--
[ramsey_aux](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Ramsey.lean)
-/
public abbrev MathlibExt.Combinatorics.Ramsey.ramsey_aux := @_root_.ramsey_aux_path


/--
[ramsey_two_uniform](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Ramsey.lean)
-/
@[path]
private lemma ramsey_two_uniform_path
  {r k : ℕ}
-- given
  (hr : 0 < r) :
-- imply
  ∃ N : ℕ, ∀ φ : Finset (Fin N) → Fin r,
    ∃ S : Finset (Fin N), S.card = k ∧ ∃ c : Fin r, ∀ T ∈ S.powersetCard 2, φ T = c := by
-- proof
  obtain ⟨N, hN⟩ := ramsey_aux_path hr (fun _ => k)
  exact ⟨N, fun φ => by
    obtain ⟨i, S, hcard, hmono⟩ := hN φ
    exact ⟨S, hcard, i, hmono⟩⟩


-- created on 2026-10-20
-- updated on 2026-12-30