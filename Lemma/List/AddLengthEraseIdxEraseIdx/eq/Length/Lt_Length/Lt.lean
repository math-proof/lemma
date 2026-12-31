module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.Buildings.code.CoxeterGroup.DeletionInjectivityHelpers
open CoxeterSystemFromDeletion


/--
[eraseIdx_eraseIdx_length](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/DeletionInjectivityHelpers.lean)
-/
@[path]
private lemma main
  {l : List α}
  {i j : ℕ}
-- given
  (h₀ : i < j)
  (h₁ : j < l.length) :
-- imply
  ((l.eraseIdx j).eraseIdx i).length + 2 = l.length := by
-- proof
  have hi_bound : i < (l.eraseIdx j).length := by
    rw [List.length_eraseIdx_of_lt h₁]
    exact Nat.lt_of_lt_of_le h₀ (Nat.le_pred_of_lt h₁)
  rw [List.length_eraseIdx_of_lt hi_bound, List.length_eraseIdx_of_lt h₁]
  omega

/--
[deletion_relation_even_length](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/DeletionInjectivityHelpers.lean)
-/
private lemma deletion_relation_even_length
  [Group W]
  {h₂ : B → W}
  {word : List B}
-- given
  (h₃ : SatisfiesDeletionConditionGen h₂)
  (h₄ : (word.map h₂).prod = 1) :
-- imply
  Even word.length := by
-- proof
  suffices ∀ n : ℕ, ∀ w : List B, w.length = n →
    (w.map h₂).prod = 1 → Even w.length from this _ word rfl h₄
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro w h₆ hw'
  if hpos : n = 0 then
    subst hpos; simp [h₆]
  else
    have hnonred : ∃ shorter : List B, shorter.length < w.length ∧
      (shorter.map h₂).prod = (w.map h₂).prod :=
      ⟨[], by simp [h₆]; omega, by simp [hw']⟩
    obtain ⟨i, j, h₀, h₁, hprod⟩ := h₃ w hnonred
    set w' := (w.eraseIdx j).eraseIdx i with hw'_def
    have hlen' : w'.length + 2 = w.length := main h₀ h₁
    have hw'_prod : (w'.map h₂).prod = 1 := by rw [hw'_def, hprod, hw']
    have hlt : w'.length < n := by omega
    have heven' := ih w'.length hlt w' rfl hw'_prod
    obtain ⟨k, hk⟩ := heven'
    exact ⟨k + 1, by omega⟩

/--
[inv_eq_self_of_involution](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/DeletionInjectivityHelpers.lean)
-/
private lemma inv_eq_self_of_involution
  [Group G]
  {g : G}
-- given
  (h : g * g = 1) :
-- imply
  g⁻¹ = g :=
-- proof
  (mul_eq_one_iff_eq_inv.mp h).symm

/--
[map_inv_eq_self_of_involutions](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/DeletionInjectivityHelpers.lean)
-/
private lemma map_inv_eq_self_of_involutions
  [Group W]
  {h₂ : B → W}
  {l : List B}
-- given
  (h₅ : ∀ s, h₂ s * h₂ s = 1) :
-- imply
  (l.map h₂).map (·⁻¹) = l.map h₂ := by
-- proof
  simp only [List.map_map]; congr 1; ext s
  exact inv_eq_self_of_involution (h₅ s)

/--
[reverse_map_prod_inv_of_involutions](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/DeletionInjectivityHelpers.lean)
-/
private lemma reverse_map_prod_inv_of_involutions
  [Group W]
  {h₂ : B → W}
  {l : List B}
-- given
  (h₅ : ∀ s, h₂ s * h₂ s = 1) :
-- imply
  ((l.reverse).map h₂).prod = ((l.map h₂).prod)⁻¹ := by
-- proof
  rw [List.map_reverse, List.prod_reverse_noncomm,
    map_inv_eq_self_of_involutions h₅]

/--
[first_half_nonreduced](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/DeletionInjectivityHelpers.lean)
-/
private lemma first_half_nonreduced
  [Group W]
  {h₂ : B → W}
  {word : List B}
  {m : ℕ}
-- given
  (h₅ : ∀ s, h₂ s * h₂ s = 1)
  (h₆ : word.length = 2 * m)
  (h₇ : m > 1)
  (h₄ : (word.map h₂).prod = 1) :
-- imply
  ∃ shorter : List B, shorter.length < (word.take (m + 1)).length ∧ (shorter.map h₂).prod = ((word.take (m + 1)).map h₂).prod := by
-- proof
  refine ⟨(word.drop (m + 1)).reverse, ?_, ?_⟩
  ·
    rw [List.length_reverse, List.length_drop, List.length_take]; omega
  ·
    have hsplit : ((word.take (m + 1)).map h₂).prod *
      ((word.drop (m + 1)).map h₂).prod = 1 := by
      rw [← List.prod_append, ← List.map_append, List.take_append_drop, h₄]
    rw [mul_eq_one_iff_eq_inv] at hsplit
    rw [reverse_map_prod_inv_of_involutions h₅, hsplit]

/--
[alternating_word_maps_to_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/DeletionInjectivityHelpers.lean)
-/
@[path]
private lemma alternating_word_maps_to_one
  [Group W]
  {h₂ : B → W}
  {s t : B}
  {m : ℕ}
-- given
  (h₅ : ∀ s, h₂ s * h₂ s = 1)
  (h₈ : ∀ s t, s ≠ t → h₂ s * h₂ t ≠ 1)
  (h_prod : (h₂ s * h₂ t) ^ m = 1) :
-- imply
  ((deletionCoxeterMatrix h₂ h₅ h₈).simple s *
    (deletionCoxeterMatrix h₂ h₅ h₈).simple t) ^ m = 1 := by
-- proof
  let M := deletionCoxeterMatrix h₂ h₅ h₈
  have h_dvd : orderOf (h₂ s * h₂ t) ∣ m := orderOf_dvd_of_pow_eq_one h_prod
  have h_M_eq : M s t = orderOf (h₂ s * h₂ t) := by
    simp only [M, deletionCoxeterMatrix, Matrix.of_apply]
  have h_M_dvd : M s t ∣ m := h_M_eq ▸ h_dvd
  have h_rel : (M.simple s * M.simple t) ^ M s t = 1 :=
    M.toCoxeterSystem.simple_mul_simple_pow s t
  obtain ⟨k, hk⟩ := h_M_dvd
  rw [hk, pow_mul, h_rel, one_pow]

/--
[consecProd_succ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/DeletionInjectivityHelpers.lean)
-/
private lemma consecProd_succ
  [Monoid W']
  {g : ℕ → W'}
  {k m : ℕ} :
-- imply
  consecProd g k (m + 1) = g k * consecProd g (k + 1) m := by
-- proof
  simp only [consecProd]
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.prod_cons, List.map_map]
  have : (fun i => g (k + i)) ∘ Nat.succ = fun i => g (k + 1 + i) := by
    ext i; show g (k + (i + 1)) = g (k + 1 + i); ring_nf
  rw [this]; simp

/--
[consecProd_succ_succ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/DeletionInjectivityHelpers.lean)
-/
private lemma consecProd_succ_succ
  [Monoid W']
  {g : ℕ → W'}
  {k m : ℕ} :
-- imply
  consecProd g k (m + 2) = g k * g (k + 1) * consecProd g (k + 2) m := by
-- proof
  rw [consecProd_succ, consecProd_succ, mul_assoc]

/--
[cycling_alternating_of_L_type](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/DeletionInjectivityHelpers.lean)
-/
private lemma cycling_alternating_of_L_type
  [Group W]
  {g : ℕ → W}
  {m : ℕ}
-- given
  (h₇ : m ≥ 2)
  (h_L : ∀ k, consecProd g k m = g (k + 2) * g (k + 1) * consecProd g (k + 2) (m - 2)) :
-- imply
  ∀ k, g k = g (k + 2) := by
-- proof
  intro k
  have hpeel : consecProd g k m =
    g k * g (k + 1) * consecProd g (k + 2) (m - 2) := by
    conv_lhs => rw [show m = m - 2 + 2 by omega]
    exact consecProd_succ_succ
  have hLk := h_L k
  rw [hpeel] at hLk
  exact mul_right_cancel (mul_right_cancel hLk)

/--
[cycling_forces_alternating](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/DeletionInjectivityHelpers.lean)
-/
private lemma cycling_forces_alternating
  [Group W]
  {h₂ : B → W}
  {word : List B}
  {m : ℕ}
-- given
  (h₆ : word.length = 2 * m)
  (h₇ : m ≥ 2)
  (h_L_type : ∀ k, consecProd (wordCyclicGen h₂ word (2 * m) h₆ (by omega)) k m = wordCyclicGen h₂ word (2 * m) h₆ (by omega) (k + 2) * wordCyclicGen h₂ word (2 * m) h₆ (by omega) (k + 1) * consecProd (wordCyclicGen h₂ word (2 * m) h₆ (by omega)) (k + 2) (m - 2)) :
-- imply
  ∀ (k : ℕ) (hk : k + 2 < word.length), h₂ (word.get ⟨k, by omega⟩) = h₂ (word.get ⟨k + 2, by omega⟩) := by
-- proof
  intro k hk
  have h := cycling_alternating_of_L_type h₇ h_L_type k
  simp only [wordCyclicGen, Nat.mod_eq_of_lt (show k < 2 * m by omega),
    Nat.mod_eq_of_lt (show k + 2 < 2 * m by omega)] at h
  exact h


-- created on 2026-10-23
-- updated on 2026-12-31
