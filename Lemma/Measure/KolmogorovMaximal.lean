module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Probability.KolmogorovMaximal
open Finset BigOperators
open MathlibExt.Probability.KolmogorovMaximal
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable {n : ℕ}
omit [DecidableEq α] [Nonempty α] in
/--
[sum_prod_pi](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
@[path]
private lemma main (g : Fin n → α → ℝ) :
  (∑ ω : Fin n → α, ∏ i, g i (ω i)) = ∏ i, ∑ a, g i a := by
  simpa [Fintype.piFinset_univ] using
    Finset.sum_prod_piFinset (s := (Finset.univ : Finset α)) (g := g)


variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable {n : ℕ}


/--
[sum_prod_pi](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
public abbrev MathlibExt.Probability.KolmogorovMaximal.sum_prod_pi := @_root_.main
/--
[single_insert](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
@[path]
private lemma single_insert_path (F : Fin n → ℝ) (k : Fin n) (v : ℝ)
  (hk : F k = v) (h1 : ∀ i, i ≠ k → F i = 1) :
  (∏ i, F i) = v := by
  have h := Finset.prod_eq_single k (fun i _ hi => h1 i hi) (fun h => absurd (Finset.mem_univ k) h)
  rwa [hk] at h


variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable {n : ℕ}


/--
[single_insert](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
public abbrev MathlibExt.Probability.KolmogorovMaximal.single_insert := @_root_.single_insert_path
/--
[double_insert](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
@[path]
private lemma double_insert_path (F : Fin n → ℝ) (k : Fin n) (hk : F k = 0) :
  (∏ i, F i) = 0 :=
Finset.prod_eq_zero (Finset.mem_univ k) hk


variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable {n : ℕ}
omit [DecidableEq α] [Nonempty α] in


/--
[double_insert](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
public abbrev MathlibExt.Probability.KolmogorovMaximal.double_insert := @_root_.double_insert_path
/--
[variance_identity](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
moments; off-diagonal cross terms vanish by independence plus mean zero.
-/
@[path]
private lemma variance_identity_path
  (p : Fin n → α → ℝ)
  (hp_sum : ∀ i, ∑ a : α, p i a = 1)
  (X : Fin n → α → ℝ)
  (h_mean : ∀ i, ∑ a : α, p i a * X i a = 0) :
  (∑ ω : Fin n → α, weight p ω * (total X ω) ^ 2)
    = ∑ i : Fin n, ∑ a : α, p i a * (X i a) ^ 2 := by
  have hdiag : ∀ i : Fin n,
    (∑ ω : Fin n → α, weight p ω * (X i (ω i) * X i (ω i)))
      = ∑ a : α, p i a * (X i a) ^ 2 := by
    intro i
    set g : Fin n → α → ℝ :=
      fun k a => if k = i then p i a * (X i a) ^ 2 else p k a with hg
    have hpt : ∀ ω : Fin n → α,
      ∏ k, g k (ω k) = weight p ω * (X i (ω i)) ^ 2 := fun ω => by
      have hmem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
      have e1 := (Finset.mul_prod_erase Finset.univ (fun k => g k (ω k)) hmem).symm
      have e2 := (Finset.mul_prod_erase Finset.univ (fun k => p k (ω k)) hmem).symm
      have hcongr : ∏ k ∈ Finset.univ.erase i, g k (ω k)
        = ∏ k ∈ Finset.univ.erase i, p k (ω k) :=
        Finset.prod_congr rfl fun k hk => by simp [hg, (Finset.mem_erase.mp hk).1]
      have hgi : g i (ω i) = p i (ω i) * (X i (ω i)) ^ 2 := by simp [hg]
      rw [show weight p ω = ∏ k, p k (ω k) from rfl, e1, e2, hgi, hcongr]; ring
    have hsum : (∑ ω : Fin n → α, weight p ω * (X i (ω i) * X i (ω i)))
      = ∏ k, ∑ a, g k a := by
      have h1 : (∑ ω : Fin n → α, weight p ω * (X i (ω i) * X i (ω i)))
        = ∑ ω : Fin n → α, ∏ k, g k (ω k) :=
        Finset.sum_congr rfl fun ω _ => by rw [hpt ω]; ring
      rw [h1, main]
    have hk : (∑ a, g i a) = ∑ a, p i a * (X i a) ^ 2 :=
      Finset.sum_congr rfl fun a _ => by simp [hg]
    have hone : ∀ k, k ≠ i → (∑ a, g k a) = 1 :=
      fun k hki => (Finset.sum_congr rfl fun a _ => by simp [hg, hki]).trans (hp_sum k)
    exact hsum.trans (single_insert_path _ i _ hk hone)
  have hoff : ∀ i j : Fin n, i ≠ j →
    (∑ ω : Fin n → α, weight p ω * (X i (ω i) * X j (ω j))) = 0 := by
    intro i j hij
    have hji : j ≠ i := Ne.symm hij
    set g : Fin n → α → ℝ := fun k a =>
      if k = i then p i a * X i a else if k = j then p j a * X j a else p k a with hg
    have hpt : ∀ ω : Fin n → α,
      ∏ k, g k (ω k) = weight p ω * (X i (ω i) * X j (ω j)) := fun ω => by
      have hmem_i : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
      have hmem_j : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
        Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      have e1 := (Finset.mul_prod_erase Finset.univ (fun k => g k (ω k)) hmem_i).symm
      have e1b := (Finset.mul_prod_erase (Finset.univ.erase i) (fun k => g k (ω k)) hmem_j).symm
      have e2 := (Finset.mul_prod_erase Finset.univ (fun k => p k (ω k)) hmem_i).symm
      have e2b := (Finset.mul_prod_erase (Finset.univ.erase i) (fun k => p k (ω k)) hmem_j).symm
      have hcongr : ∏ k ∈ (Finset.univ.erase i).erase j, g k (ω k)
        = ∏ k ∈ (Finset.univ.erase i).erase j, p k (ω k) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        simp only [Finset.mem_erase] at hk
        obtain ⟨hkj, hki, -⟩ := hk
        simp [hg, hki, hkj]
      have hgi : g i (ω i) = p i (ω i) * X i (ω i) := by simp [hg]
      have hgj : g j (ω j) = p j (ω j) * X j (ω j) := by simp [hg, hji]
      rw [show weight p ω = ∏ k, p k (ω k) from rfl, e1, e1b, e2, e2b, hgi, hgj, hcongr]; ring
    have hsum : (∑ ω : Fin n → α, weight p ω * (X i (ω i) * X j (ω j)))
      = ∏ k, ∑ a, g k a := by
      have h1 : (∑ ω : Fin n → α, weight p ω * (X i (ω i) * X j (ω j)))
        = ∑ ω : Fin n → α, ∏ k, g k (ω k) :=
        Finset.sum_congr rfl fun ω _ => (hpt ω).symm
      rw [h1, main]
    rw [hsum]
    exact double_insert_path _ i ((Finset.sum_congr rfl fun a _ => by simp [hg]).trans (h_mean i))
  have hsq : ∀ ω : Fin n → α, (total X ω) ^ 2
    = ∑ i : Fin n, ∑ j : Fin n, X i (ω i) * X j (ω j) :=
    fun ω => by
      rw [pow_two, show total X ω = ∑ j, X j (ω j) from rfl]
      exact Fintype.sum_mul_sum _ _
  have hLHS : (∑ ω : Fin n → α, weight p ω * (total X ω) ^ 2)
    = ∑ i : Fin n, ∑ j : Fin n, ∑ ω : Fin n → α,
      weight p ω * (X i (ω i) * X j (ω j)) := by
    have h1 : (∑ ω : Fin n → α, weight p ω * (total X ω) ^ 2)
      = ∑ ω : Fin n → α, ∑ i : Fin n, ∑ j : Fin n,
        weight p ω * (X i (ω i) * X j (ω j)) :=
      Finset.sum_congr rfl fun ω _ => by
        rw [hsq ω, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [h1, Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hLHS]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : ∀ j ∈ (Finset.univ : Finset (Fin n)), j ≠ i →
    (∑ ω : Fin n → α, weight p ω * (X i (ω i) * X j (ω j))) = 0 :=
    fun j _ hji => hoff i j (Ne.symm hji)
  exact (Finset.sum_eq_single i h0 (fun h => absurd (Finset.mem_univ i) h)).trans (hdiag i)


variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable {n : ℕ}
omit [DecidableEq α] [Nonempty α] in


/--
[variance_identity](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
moments; off-diagonal cross terms vanish by independence plus mean zero.
-/
public abbrev MathlibExt.Probability.KolmogorovMaximal.variance_identity := @_root_.variance_identity_path
/--
[firstHit_disjoint](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
@[path]
private lemma firstHit_disjoint_path (X : Fin n → α → ℝ) (lam : ℝ) (k₁ k₂ : Fin n)
  (h : k₁ ≠ k₂) : Disjoint (firstHit X lam k₁) (firstHit X lam k₂) := by
  rw [Finset.disjoint_left]
  intro ω h1 h2
  simp only [firstHit, Finset.mem_filter] at h1 h2
  obtain ⟨_, hge1, hfirst1⟩ := h1
  obtain ⟨_, hge2, hfirst2⟩ := h2
  obtain hlt | heq | hgt := lt_trichotomy k₁ k₂
  · exact absurd hge1 (not_le_of_gt (hfirst2 k₁ hlt))
  · exact h heq
  · exact absurd hge2 (not_le_of_gt (hfirst1 k₂ hgt))


variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable {n : ℕ}
omit [Nonempty α] in


/--
[firstHit_disjoint](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
public abbrev MathlibExt.Probability.KolmogorovMaximal.firstHit_disjoint := @_root_.firstHit_disjoint_path
/--
[badSet_eq_biUnion](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
@[path]
private lemma badSet_eq_biUnion_path (X : Fin n → α → ℝ) (lam : ℝ) :
  badSet X lam = Finset.univ.biUnion (fun k => firstHit X lam k) := by
  apply Finset.Subset.antisymm
  · intro ω hω
    rw [badSet, Finset.mem_filter] at hω
    obtain ⟨_, i, hi⟩ := hω
    set S : Finset (Fin n) :=
      Finset.univ.filter (fun i : Fin n => |partialSum X i ω| ≥ lam) with hS
    have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hne : S.Nonempty := ⟨i, hmem⟩
    set k₀ : Fin n := S.min' hne with hk₀
    have hk₀ge : |partialSum X k₀ ω| ≥ lam :=
      (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
    have hfirst : ∀ j : Fin n, j < k₀ → |partialSum X j ω| < lam := by
      intro j hlt
      obtain h | h := lt_or_ge (|partialSum X j ω|) lam
      · exact h
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
        exact absurd (Finset.min'_le S j hjS) (not_le_of_gt hlt)
    rw [Finset.mem_biUnion]
    refine ⟨k₀, Finset.mem_univ k₀, ?_⟩
    rw [firstHit, Finset.mem_filter]
    exact ⟨Finset.mem_univ ω, hk₀ge, hfirst⟩
  · intro ω hω
    rw [Finset.mem_biUnion] at hω
    obtain ⟨k, _, hk⟩ := hω
    simp only [firstHit, Finset.mem_filter] at hk
    obtain ⟨-, hkge, -⟩ := hk
    rw [badSet, Finset.mem_filter]
    exact ⟨Finset.mem_univ ω, k, hkge⟩


variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable {n : ℕ}
omit [DecidableEq α] [Nonempty α] in


/--
[badSet_eq_biUnion](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
public abbrev MathlibExt.Probability.KolmogorovMaximal.badSet_eq_biUnion := @_root_.badSet_eq_biUnion_path
/--
[sum_prod_pi_subtype](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
@[path]
private lemma sum_prod_pi_subtype_path (ι : Type*) [Fintype ι] [DecidableEq ι]
  (g : ι → α → ℝ) :
  (∑ ω : ι → α, ∏ i, g i (ω i)) = ∏ i, ∑ a, g i a := by
  simpa [Fintype.piFinset_univ] using
    Finset.sum_prod_piFinset (s := (Finset.univ : Finset α)) (g := g)


variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable {n : ℕ}
omit [Fintype α] [DecidableEq α] [Nonempty α] in


/--
[sum_prod_pi_subtype](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
public abbrev MathlibExt.Probability.KolmogorovMaximal.sum_prod_pi_subtype := @_root_.sum_prod_pi_subtype_path
/--
[e_symm_past](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
@[path]
private lemma e_symm_past_path (k : Fin n)
  (u : {j : Fin n // j ≤ k} → α) (v : {j : Fin n // ¬ j ≤ k} → α)
  (j : {j : Fin n // j ≤ k}) :
  (splitEquiv k).symm (u, v) j.1 = u j :=
dite_eq_left j.2


variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable {n : ℕ}
omit [Fintype α] [DecidableEq α] [Nonempty α] in


/--
[e_symm_past](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
public abbrev MathlibExt.Probability.KolmogorovMaximal.e_symm_past := @_root_.e_symm_past_path
/--
[e_symm_fut](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
@[path]
private lemma e_symm_fut_path (k : Fin n)
  (u : {j : Fin n // j ≤ k} → α) (v : {j : Fin n // ¬ j ≤ k} → α)
  (j : {j : Fin n // ¬ j ≤ k}) :
  (splitEquiv k).symm (u, v) j.1 = v j :=
dite_eq_right j.2


variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable {n : ℕ}
omit [Fintype α] [DecidableEq α] [Nonempty α] in


/--
[e_symm_fut](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
public abbrev MathlibExt.Probability.KolmogorovMaximal.e_symm_fut := @_root_.e_symm_fut_path
/--
[weight_split](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
@[path]
private lemma weight_split_path (p : Fin n → α → ℝ) (k : Fin n)
  (u : {j : Fin n // j ≤ k} → α) (v : {j : Fin n // ¬ j ≤ k} → α) :
  weight p ((splitEquiv k).symm (u, v))
    = (∏ j : {j : Fin n // j ≤ k}, p ↑j (u j))
      * (∏ j : {j : Fin n // ¬ j ≤ k}, p ↑j (v j)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n))
    (fun j => j ≤ k) (fun j => p j (((splitEquiv k).symm (u, v)) j))
  have hpast : (∏ j : {j : Fin n // j ≤ k}, p ↑j (u j))
    = ∏ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j ≤ k),
      p j (((splitEquiv k).symm (u, v)) j) :=
    Finset.prod_bij (fun j _ => j.1) (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun j₁ _ j₂ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ => by rw [e_symm_past_path k u v j])
  have hfut : (∏ j : {j : Fin n // ¬ j ≤ k}, p ↑j (v j))
    = ∏ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => ¬ j ≤ k),
      p j (((splitEquiv k).symm (u, v)) j) :=
    Finset.prod_bij (fun j _ => j.1) (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun j₁ _ j₂ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ => by rw [e_symm_fut_path k u v j])
  have hwrw : weight p ((splitEquiv k).symm (u, v))
    = ∏ j ∈ (Finset.univ : Finset (Fin n)),
      p j (((splitEquiv k).symm (u, v)) j) := rfl
  rw [hwrw, hpast, hfut]
  exact hsplit.symm


variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable {n : ℕ}
omit [Fintype α] [DecidableEq α] [Nonempty α] in


/--
[weight_split](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
public abbrev MathlibExt.Probability.KolmogorovMaximal.weight_split := @_root_.weight_split_path
/--
[partialSum_split](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
@[path]
private lemma partialSum_split_path (X : Fin n → α → ℝ) (k : Fin n)
  (u : {j : Fin n // j ≤ k} → α) (v : {j : Fin n // ¬ j ≤ k} → α) :
  partialSum X k ((splitEquiv k).symm (u, v))
    = ∑ j : {j : Fin n // j ≤ k}, X ↑j (u j) := by
  have h : (∑ j : {j : Fin n // j ≤ k}, X ↑j (u j))
    = ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j ≤ k),
      X j (((splitEquiv k).symm (u, v)) j) :=
    Finset.sum_bij (fun j _ => j.1) (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun j₁ _ j₂ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ => by rw [e_symm_past_path k u v j])
  have hprw : partialSum X k ((splitEquiv k).symm (u, v))
    = ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j ≤ k),
      X j (((splitEquiv k).symm (u, v)) j) := rfl
  rw [hprw]
  exact h.symm


variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable {n : ℕ}
omit [Fintype α] [DecidableEq α] [Nonempty α] in


/--
[partialSum_split](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
public abbrev MathlibExt.Probability.KolmogorovMaximal.partialSum_split := @_root_.partialSum_split_path
/--
[total_eq_partialSum_add_remainder](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
@[path]
private lemma total_eq_partialSum_add_remainder_path (X : Fin n → α → ℝ) (k : Fin n)
  (ω : Fin n → α) :
  total X ω = partialSum X k ω + remainder X k ω :=
  (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ≤ k) (fun j => X j (ω j))).symm


variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable {n : ℕ}
omit [Fintype α] [DecidableEq α] [Nonempty α] in


/--
[total_eq_partialSum_add_remainder](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
public abbrev MathlibExt.Probability.KolmogorovMaximal.total_eq_partialSum_add_remainder := @_root_.total_eq_partialSum_add_remainder_path
/--
[remainder_split](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
@[path]
private lemma remainder_split_path (X : Fin n → α → ℝ) (k : Fin n)
  (u : {j : Fin n // j ≤ k} → α) (v : {j : Fin n // ¬ j ≤ k} → α) :
  remainder X k ((splitEquiv k).symm (u, v))
    = ∑ j : {j : Fin n // ¬ j ≤ k}, X ↑j (v j) := by
  have h : (∑ j : {j : Fin n // ¬ j ≤ k}, X ↑j (v j))
    = ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => ¬ j ≤ k),
      X j (((splitEquiv k).symm (u, v)) j) :=
    Finset.sum_bij (fun j _ => j.1) (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun j₁ _ j₂ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ => by rw [e_symm_fut_path k u v j])
  have hrrw : remainder X k ((splitEquiv k).symm (u, v))
    = ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => ¬ j ≤ k),
      X j (((splitEquiv k).symm (u, v)) j) := rfl
  rw [hrrw]
  exact h.symm


variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable {n : ℕ}
omit [Fintype α] [DecidableEq α] [Nonempty α] in


/--
[remainder_split](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
public abbrev MathlibExt.Probability.KolmogorovMaximal.remainder_split := @_root_.remainder_split_path
/--
[partialSum_le_past](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
@[path]
private lemma partialSum_le_past_path (X : Fin n → α → ℝ) (k : Fin n) (j' : Fin n)
  (hj' : j' ≤ k) (u : {j : Fin n // j ≤ k} → α)
  (v v' : {j : Fin n // ¬ j ≤ k} → α) :
  partialSum X j' ((splitEquiv k).symm (u, v))
    = partialSum X j' ((splitEquiv k).symm (u, v')) := by
  have hsum : ∀ ω ω' : Fin n → α, (∀ j : Fin n, j ≤ j' → ω j = ω' j) →
    partialSum X j' ω = partialSum X j' ω' :=
    fun ω ω' hEq => by
      unfold partialSum
      exact Finset.sum_congr rfl fun j hj => by rw [hEq j (Finset.mem_filter.mp hj).2]
  exact hsum _ _ fun j hj => by
    have hjk : j ≤ k := le_trans hj hj'
    rw [e_symm_past_path k u v ⟨j, hjk⟩, e_symm_past_path k u v' ⟨j, hjk⟩]


variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable {n : ℕ}
omit [DecidableEq α] [Nonempty α] in


/--
[partialSum_le_past](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
public abbrev MathlibExt.Probability.KolmogorovMaximal.partialSum_le_past := @_root_.partialSum_le_past_path
/--
[mem_firstHit_past](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
@[path]
private lemma mem_firstHit_past_path (X : Fin n → α → ℝ) (lam : ℝ) (k : Fin n)
  (u : {j : Fin n // j ≤ k} → α) (v v' : {j : Fin n // ¬ j ≤ k} → α) :
  ((splitEquiv k).symm (u, v) ∈ firstHit X lam k)
    ↔ ((splitEquiv k).symm (u, v') ∈ firstHit X lam k) := by
  have h : ∀ j' : Fin n, j' ≤ k →
    partialSum X j' ((splitEquiv k).symm (u, v))
      = partialSum X j' ((splitEquiv k).symm (u, v')) :=
    fun j' hj' => partialSum_le_past_path X k j' hj' u v v'
  simp only [firstHit, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hge, hf⟩
    refine ⟨?_, ?_⟩
    · rwa [← h k le_rfl]
    · intro j' hj'; rw [← h j' (le_of_lt hj')]; exact hf j' hj'
  · rintro ⟨hge, hf⟩
    refine ⟨?_, ?_⟩
    · rwa [h k le_rfl]
    · intro j' hj'; rw [h j' (le_of_lt hj')]; exact hf j' hj'


variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable {n : ℕ}
omit [Nonempty α] in


/--
[mem_firstHit_past](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
public abbrev MathlibExt.Probability.KolmogorovMaximal.mem_firstHit_past := @_root_.mem_firstHit_past_path
/--
[firstHit_eq_map](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
@[path]
private lemma firstHit_eq_map_path (X : Fin n → α → ℝ) (lam : ℝ) (k : Fin n) :
  firstHit X lam k
    = (pastHit X lam k ×ˢ (Finset.univ : Finset ({j : Fin n // ¬ j ≤ k} → α))).map
      (splitEquiv k).symm.toEmbedding := by
  apply Finset.Subset.antisymm
  · intro ω hω
    have hω' : ω = (splitEquiv k).symm ((splitEquiv k) ω) :=
      ((splitEquiv k).symm_apply_apply ω).symm
    rw [hω', Finset.mem_map]
    refine ⟨(((splitEquiv k) ω).1, ((splitEquiv k) ω).2), ?_, rfl⟩
    rw [Finset.mem_product]
    refine ⟨?_, Finset.mem_univ _⟩
    rw [pastHit, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ((splitEquiv k) ω).2, ?_⟩
    rwa [(splitEquiv k).symm_apply_apply ω]
  · intro ω hω
    rw [Finset.mem_map] at hω
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := hω
    obtain ⟨hu, -⟩ := Finset.mem_product.mp huv
    obtain ⟨-, v', hv'⟩ := Finset.mem_filter.mp hu
    exact (mem_firstHit_past_path X lam k u v' v).mp hv'


variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable {n : ℕ}
omit [Nonempty α] in


/--
[firstHit_eq_map](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
public abbrev MathlibExt.Probability.KolmogorovMaximal.firstHit_eq_map := @_root_.firstHit_eq_map_path
/--
[sum_firstHit_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
@[path]
private lemma sum_firstHit_eq_path (X : Fin n → α → ℝ) (lam : ℝ) (k : Fin n)
  (f : (Fin n → α) → ℝ) :
  ∑ ω ∈ firstHit X lam k, f ω
    = ∑ u ∈ pastHit X lam k, ∑ v : {j : Fin n // ¬ j ≤ k} → α,
      f ((splitEquiv k).symm (u, v)) := by
  rw [firstHit_eq_map_path, Finset.sum_map, Finset.sum_product]
  rfl


variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable {n : ℕ}
omit [DecidableEq α] [Nonempty α] in


/--
[sum_firstHit_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
public abbrev MathlibExt.Probability.KolmogorovMaximal.sum_firstHit_eq := @_root_.sum_firstHit_eq_path
/--
[sum_fut_weight_mul_coord](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
@[path]
private lemma sum_fut_weight_mul_coord_path (p : Fin n → α → ℝ)
  (_hp_sum : ∀ i, ∑ a : α, p i a = 1)
  (X : Fin n → α → ℝ)
  (h_mean : ∀ i, ∑ a : α, p i a * X i a = 0)
  (k : Fin n) (j₀ : {j : Fin n // ¬ j ≤ k}) :
  (∑ v : {j : Fin n // ¬ j ≤ k} → α,
    (∏ j : {j : Fin n // ¬ j ≤ k}, p ↑j (v j)) * (X ↑j₀ (v j₀))) = 0 := by
  set g : {j : Fin n // ¬ j ≤ k} → α → ℝ :=
    fun j a => if j = j₀ then p ↑j a * X ↑j a else p ↑j a with hg
  have hpt : ∀ v : {j : Fin n // ¬ j ≤ k} → α,
    ∏ j, g j (v j)
      = (∏ j : {j : Fin n // ¬ j ≤ k}, p ↑j (v j)) * (X ↑j₀ (v j₀)) := fun v => by
    have hmem : j₀ ∈ (Finset.univ : Finset {j : Fin n // ¬ j ≤ k}) := Finset.mem_univ j₀
    have e1 := (Finset.mul_prod_erase
      (Finset.univ : Finset {j : Fin n // ¬ j ≤ k})
      (fun j => g j (v j)) hmem).symm
    have e2 := (Finset.mul_prod_erase
      (Finset.univ : Finset {j : Fin n // ¬ j ≤ k})
      (fun j => p ↑j (v j)) hmem).symm
    have hcongr : ∏ j ∈ (Finset.univ : Finset {j : Fin n // ¬ j ≤ k}).erase j₀, g j (v j)
      = ∏ j ∈ (Finset.univ : Finset {j : Fin n // ¬ j ≤ k}).erase j₀, p ↑j (v j) :=
      Finset.prod_congr rfl fun j hj => by simp [hg, (Finset.mem_erase.mp hj).1]
    have hgj : g j₀ (v j₀) = p ↑j₀ (v j₀) * X ↑j₀ (v j₀) := by simp [hg]
    rw [e1, e2, hgj, hcongr]; ring
  have hsum : (∑ v : {j : Fin n // ¬ j ≤ k} → α,
    (∏ j : {j : Fin n // ¬ j ≤ k}, p ↑j (v j)) * (X ↑j₀ (v j₀)))
    = ∏ j : {j : Fin n // ¬ j ≤ k}, ∑ a, g j a := by
    have h1 : (∑ v : {j : Fin n // ¬ j ≤ k} → α,
      (∏ j : {j : Fin n // ¬ j ≤ k}, p ↑j (v j)) * (X ↑j₀ (v j₀)))
      = ∑ v : {j : Fin n // ¬ j ≤ k} → α, ∏ j, g j (v j) :=
      Finset.sum_congr rfl fun v _ => (hpt v).symm
    rw [h1]; exact sum_prod_pi_subtype_path _ g
  rw [hsum]
  exact Finset.prod_eq_zero (Finset.mem_univ j₀)
    ((Finset.sum_congr rfl fun a _ => by simp [hg]).trans (h_mean ↑j₀))


variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable {n : ℕ}
omit [DecidableEq α] [Nonempty α] in


/--
[sum_fut_weight_mul_coord](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
public abbrev MathlibExt.Probability.KolmogorovMaximal.sum_fut_weight_mul_coord := @_root_.sum_fut_weight_mul_coord_path
/--
[cross_term_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
@[path]
private lemma cross_term_zero_path
  (p : Fin n → α → ℝ)
  (hp_sum : ∀ i, ∑ a : α, p i a = 1)
  (X : Fin n → α → ℝ)
  (h_mean : ∀ i, ∑ a : α, p i a * X i a = 0)
  (lam : ℝ) (k : Fin n) :
  (∑ ω ∈ firstHit X lam k, weight p ω * (partialSum X k ω * remainder X k ω)) = 0 := by
  classical
  rw [sum_firstHit_eq_path X lam k]
  refine Finset.sum_eq_zero fun u _ => ?_
  have hfac : ∀ v : {j : Fin n // ¬ j ≤ k} → α,
    weight p ((splitEquiv k).symm (u, v)) *
      (partialSum X k ((splitEquiv k).symm (u, v)) * remainder X k ((splitEquiv k).symm (u, v)))
    = ((∏ j : {j : Fin n // j ≤ k}, p ↑j (u j))
      * (∑ j : {j : Fin n // j ≤ k}, X ↑j (u j))) *
      ((∏ j : {j : Fin n // ¬ j ≤ k}, p ↑j (v j))
        * (∑ j : {j : Fin n // ¬ j ≤ k}, X ↑j (v j))) :=
    fun v => by
      rw [weight_split_path p k u v, partialSum_split_path X k u v,
        remainder_split_path X k u v]
      ring
  have hexpand : ∀ v : {j : Fin n // ¬ j ≤ k} → α,
    (∏ j : {j : Fin n // ¬ j ≤ k}, p ↑j (v j))
      * (∑ j : {j : Fin n // ¬ j ≤ k}, X ↑j (v j))
    = ∑ j : {j : Fin n // ¬ j ≤ k},
      (∏ j' : {j : Fin n // ¬ j ≤ k}, p ↑j' (v j')) * X ↑j (v j) :=
    fun v => by rw [Finset.mul_sum]
  have hfut : (∑ v : {j : Fin n // ¬ j ≤ k} → α,
    (∏ j : {j : Fin n // ¬ j ≤ k}, p ↑j (v j))
      * (∑ j : {j : Fin n // ¬ j ≤ k}, X ↑j (v j))) = 0 := by
    rw [Finset.sum_congr rfl (fun v _ => hexpand v), Finset.sum_comm]
    exact Finset.sum_eq_zero fun j₀ _ => sum_fut_weight_mul_coord_path p hp_sum X h_mean k j₀
  have hsum : (∑ v : {j : Fin n // ¬ j ≤ k} → α,
    weight p ((splitEquiv k).symm (u, v)) *
      (partialSum X k ((splitEquiv k).symm (u, v)) *
        remainder X k ((splitEquiv k).symm (u, v))))
    = ((∏ j : {j : Fin n // j ≤ k}, p ↑j (u j))
      * (∑ j : {j : Fin n // j ≤ k}, X ↑j (u j))) *
      (∑ v : {j : Fin n // ¬ j ≤ k} → α,
        (∏ j : {j : Fin n // ¬ j ≤ k}, p ↑j (v j))
          * (∑ j : {j : Fin n // ¬ j ≤ k}, X ↑j (v j))) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => hfac v
  rw [hsum, hfut, mul_zero]


variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable {n : ℕ}
omit [DecidableEq α] [Nonempty α] in


/--
[cross_term_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
public abbrev MathlibExt.Probability.KolmogorovMaximal.cross_term_zero := @_root_.cross_term_zero_path
/--
[per_k_estimate](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
@[path]
private lemma per_k_estimate_path
  (p : Fin n → α → ℝ)
  (hp_nonneg : ∀ i a, 0 ≤ p i a)
  (hp_sum : ∀ i, ∑ a : α, p i a = 1)
  (X : Fin n → α → ℝ)
  (h_mean : ∀ i, ∑ a : α, p i a * X i a = 0)
  (lam : ℝ) (hlam : 0 < lam) (k : Fin n) :
  lam ^ 2 * (∑ ω ∈ firstHit X lam k, weight p ω)
    ≤ ∑ ω ∈ firstHit X lam k, weight p ω * (total X ω) ^ 2 := by
  have hw_nonneg : ∀ ω ∈ firstHit X lam k, 0 ≤ weight p ω :=
    fun ω _ => by unfold weight; exact Finset.prod_nonneg fun i _ => hp_nonneg i (ω i)
  have hsq : ∀ ω ∈ firstHit X lam k, lam ^ 2 ≤ (partialSum X k ω) ^ 2 := by
    intro ω hω
    simp only [firstHit, Finset.mem_filter] at hω
    obtain ⟨-, hge, -⟩ := hω
    have h1 : lam ≤ |partialSum X k ω| := hge
    have h2 : -|partialSum X k ω| ≤ lam := le_trans (neg_nonpos.mpr (abs_nonneg _)) hlam.le
    have h3 : lam ^ 2 ≤ |partialSum X k ω| ^ 2 := sq_le_sq' h2 h1
    rwa [sq_abs] at h3
  have hpt : ∀ ω ∈ firstHit X lam k,
    lam ^ 2 * weight p ω ≤ weight p ω * (partialSum X k ω) ^ 2 :=
    fun ω hω => by
      rw [mul_comm (lam ^ 2) _]
      exact mul_le_mul_of_nonneg_left (hsq ω hω) (hw_nonneg ω hω)
  have hsum1 : lam ^ 2 * (∑ ω ∈ firstHit X lam k, weight p ω)
    ≤ ∑ ω ∈ firstHit X lam k, weight p ω * (partialSum X k ω) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun ω hω => hpt ω hω
  have hexpand : ∀ ω : Fin n → α, weight p ω * (total X ω) ^ 2
    = weight p ω * (partialSum X k ω) ^ 2
      + weight p ω * (2 * (partialSum X k ω * remainder X k ω))
      + weight p ω * (remainder X k ω) ^ 2 :=
    fun ω => by rw [total_eq_partialSum_add_remainder_path X k ω]; ring
  have hsum2 : (∑ ω ∈ firstHit X lam k, weight p ω * (total X ω) ^ 2)
    = (∑ ω ∈ firstHit X lam k, weight p ω * (partialSum X k ω) ^ 2)
      + (∑ ω ∈ firstHit X lam k, weight p ω * (2 * (partialSum X k ω * remainder X k ω)))
      + (∑ ω ∈ firstHit X lam k, weight p ω * (remainder X k ω) ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => hexpand ω
  have hcross2 : (∑ ω ∈ firstHit X lam k,
    weight p ω * (2 * (partialSum X k ω * remainder X k ω))) = 0 := by
    have hfactor : (∑ ω ∈ firstHit X lam k,
      weight p ω * (2 * (partialSum X k ω * remainder X k ω)))
      = 2 * (∑ ω ∈ firstHit X lam k,
        weight p ω * (partialSum X k ω * remainder X k ω)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
    rw [hfactor, cross_term_zero_path p hp_sum X h_mean lam k, mul_zero]
  have hrem_nonneg : 0 ≤ ∑ ω ∈ firstHit X lam k, weight p ω * (remainder X k ω) ^ 2 :=
    Finset.sum_nonneg fun ω hω => mul_nonneg (hw_nonneg ω hω) (sq_nonneg _)
  have hsum3 : (∑ ω ∈ firstHit X lam k, weight p ω * (partialSum X k ω) ^ 2)
    ≤ ∑ ω ∈ firstHit X lam k, weight p ω * (total X ω) ^ 2 := by
    rw [hsum2, hcross2, add_zero]; exact le_add_of_nonneg_right hrem_nonneg
  exact le_trans hsum1 hsum3


/--
[per_k_estimate](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
public abbrev MathlibExt.Probability.KolmogorovMaximal.per_k_estimate := @_root_.per_k_estimate_path


/--
[kolmogorov_maximal_inequality](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/KolmogorovMaximal.lean)
-/
@[path]
private lemma kolmogorov_maximal_inequality_path
  [DecidableEq α] [Fintype α] [Nonempty α]
  {n : ℕ}
  {p X : Fin n → α → ℝ}
  {lam : ℝ}
-- given
  (hp_nonneg : ∀ i a, 0 ≤ p i a)
  (hp_sum : ∀ i, ∑ a : α, p i a = 1)
  (h_mean : ∀ i, ∑ a : α, p i a * X i a = 0)
  (hlam : 0 < lam) :
-- imply
  (∑ ω ∈ Finset.univ.filter
    (fun ω : Fin n → α =>
    ∃ i : Fin n,
    |∑ j ∈ Finset.univ.filter
    (fun j : Fin n => j ≤ i), X j (ω j)| ≥ lam),
    ∏ i : Fin n, p i (ω i))
    ≤ (∑ i : Fin n, ∑ a : α, p i a * (X i a) ^ 2) / lam ^ 2 := by
-- proof
  classical
  have _ne : Nonempty α := inferInstance
  change (∑ ω ∈ badSet X lam, weight p ω) ≤ _
  rw [badSet_eq_biUnion_path X lam]
  have hdisj : ∀ k₁ ∈ (Finset.univ : Finset (Fin n)),
    ∀ k₂ ∈ (Finset.univ : Finset (Fin n)),
    k₁ ≠ k₂ → Disjoint (firstHit X lam k₁) (firstHit X lam k₂) :=
    fun k₁ _ k₂ _ h => firstHit_disjoint_path X lam k₁ k₂ h
  rw [Finset.sum_biUnion hdisj]
  have hlam2 : 0 < lam ^ 2 := pow_pos hlam 2
  rw [le_div_iff₀ hlam2]
  have hper : ∀ k ∈ (Finset.univ : Finset (Fin n)),
    lam ^ 2 * (∑ ω ∈ firstHit X lam k, weight p ω)
      ≤ ∑ ω ∈ firstHit X lam k, weight p ω * (total X ω) ^ 2 :=
    fun k _ => per_k_estimate_path p hp_nonneg hp_sum X h_mean lam hlam k
  have hsum_le : lam ^ 2 *
    (∑ k ∈ (Finset.univ : Finset (Fin n)),
      ∑ ω ∈ firstHit X lam k, weight p ω)
    ≤ ∑ k ∈ (Finset.univ : Finset (Fin n)),
      ∑ ω ∈ firstHit X lam k, weight p ω * (total X ω) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk => hper k hk
  have hbi : (∑ k ∈ (Finset.univ : Finset (Fin n)),
    ∑ ω ∈ firstHit X lam k, weight p ω * (total X ω) ^ 2)
    = ∑ ω ∈ (Finset.univ : Finset (Fin n)).biUnion (fun k => firstHit X lam k),
      weight p ω * (total X ω) ^ 2 :=
    (Finset.sum_biUnion hdisj).symm
  have hsub : (Finset.univ : Finset (Fin n)).biUnion (fun k => firstHit X lam k) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hnonneg : ∀ ω ∈ (Finset.univ : Finset (Fin n → α)),
    0 ≤ weight p ω * (total X ω) ^ 2 :=
    fun ω _ => mul_nonneg
      (by
        unfold weight
        exact Finset.prod_nonneg fun i _ => hp_nonneg i (ω i))
      (sq_nonneg _)
  have hle_univ : (∑ ω ∈ (Finset.univ : Finset (Fin n)).biUnion (fun k => firstHit X lam k),
    weight p ω * (total X ω) ^ 2)
    ≤ ∑ ω : Fin n → α, weight p ω * (total X ω) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => hnonneg ω (Finset.mem_univ ω)
  have hvar : (∑ ω : Fin n → α, weight p ω * (total X ω) ^ 2)
    = ∑ i : Fin n, ∑ a : α, p i a * (X i a) ^ 2 :=
    variance_identity_path p hp_sum X h_mean
  calc (∑ k ∈ (Finset.univ : Finset (Fin n)),
    ∑ ω ∈ firstHit X lam k, weight p ω) * lam ^ 2
    = lam ^ 2 * (∑ k ∈ (Finset.univ : Finset (Fin n)),
      ∑ ω ∈ firstHit X lam k, weight p ω) := mul_comm _ _
    _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin n)),
      ∑ ω ∈ firstHit X lam k, weight p ω * (total X ω) ^ 2 := hsum_le
    _ = ∑ ω ∈ (Finset.univ : Finset (Fin n)).biUnion
      (fun k => firstHit X lam k),
      weight p ω * (total X ω) ^ 2 := hbi
    _ ≤ ∑ ω : Fin n → α, weight p ω * (total X ω) ^ 2 := hle_univ
    _ = ∑ i : Fin n, ∑ a : α, p i a * (X i a) ^ 2 := hvar


-- created on 2026-10-20
-- updated on 2026-12-30