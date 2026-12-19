module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Schnirelmann
public import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Finset
open scoped Pointwise
open MathlibExt.Combinatorics.Schnirelmann


/--
[schnirelmannCount_mono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
@[path]
private lemma main
  {A B : Set ℕ} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
-- given
  (h : A ⊆ B)
  (n : ℕ) :
-- imply
  schnirelmannCount A n ≤ schnirelmannCount B n := by
-- proof
  apply card_le_card
  intro x hx
  simp only [mem_filter, mem_Ioc] at hx ⊢
  exact ⟨hx.1, h hx.2⟩

/--
[schnirelmannCount_eq_succ_of_max](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
@[path]
private lemma schnirelmannCount_eq_succ_of_max_path
  {A : Set ℕ} [DecidablePred (· ∈ A)]
  {a n : ℕ}
-- given
  (h₀ : a > 0)
  (h₁ : a ≤ n)
  (h₂ : a ∈ A)
  (h₃ : ∀ x ∈ A, x ≤ n → x ≤ a) :
-- imply
  schnirelmannCount A n = schnirelmannCount A (a - 1) + 1 := by
-- proof
  have heq : {x ∈ Ioc 0 n | x ∈ A} = insert a {x ∈ Ioc 0 (a - 1) | x ∈ A} := by
    ext x
    simp only [mem_filter, mem_Ioc, mem_insert]
    constructor
    ·
      rintro ⟨⟨hx0, hxn⟩, hxA⟩
      have hxa := h₃ x hxA hxn
      obtain rfl | hxa := hxa.eq_or_lt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hx0, by omega⟩, hxA⟩
    ·
      rintro (rfl | ⟨⟨hx0, hxa⟩, hxA⟩)
      · exact ⟨⟨h₀, h₁⟩, h₂⟩
      · exact ⟨⟨hx0, hxa.trans (Nat.pred_le _ |>.trans h₁)⟩, hxA⟩
  dsimp [schnirelmannCount]
  rw [heq, card_insert_of_notMem]
  simp

/--
[schnirelmannCount_sumset_growth](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
@[path]
private lemma schnirelmannCount_sumset_growth_path
  {A B : Set ℕ} [DecidablePred (· ∈ B)] [DecidablePred (· ∈ A + B)]
  {a n : ℕ}
-- given
  (h₀ : a > 0)
  (h₁ : a ≤ n)
  (h₂ : a ∈ A)
  (h₃ : 0 ∈ B) :
-- imply
  schnirelmannCount (A + B) (a - 1) + schnirelmannCount B (n - a) + 1 ≤
    schnirelmannCount (A + B) n := by
-- proof
  let low := {x ∈ Ioc 0 (a - 1) | x ∈ A + B}
  let bs := {b ∈ Ioc 0 (n - a) | b ∈ B}
  let high := insert a (bs.image fun b ↦ a + b)
  have ha_not_image : a ∉ bs.image (fun b ↦ a + b) := by
    simp only [mem_image, not_exists]
    intro b hb
    simp only [bs, mem_filter, mem_Ioc] at hb
    omega
  have hhighcard : #high = schnirelmannCount B (n - a) + 1 := by
    rw [show high = insert a (bs.image fun b ↦ a + b) from rfl,
      card_insert_of_notMem ha_not_image, card_image_of_injective]
    · rfl
    · exact fun _ _ h ↦ Nat.add_left_cancel h
  have hdisj : Disjoint low high := by
    rw [disjoint_left]
    intro x hxlow hxhigh
    have hxle : x ≤ a - 1 := by
      simp only [low, mem_filter, mem_Ioc] at hxlow
      exact hxlow.1.2
    have hax : a ≤ x := by
      simp only [high, mem_insert, mem_image] at hxhigh
      obtain rfl | ⟨b, _, rfl⟩ := hxhigh
      · exact le_rfl
      · exact Nat.le_add_right _ _
    omega
  have hunion : low ∪ high ⊆ {x ∈ Ioc 0 n | x ∈ A + B} := by
    intro x hx
    simp only [mem_filter, mem_Ioc]
    obtain hxlow | hxhigh := mem_union.mp hx
    ·
      simp only [low, mem_filter, mem_Ioc] at hxlow
      exact ⟨⟨hxlow.1.1, hxlow.1.2.trans (Nat.pred_le _ |>.trans h₁)⟩, hxlow.2⟩
    ·
      simp only [high, mem_insert, mem_image] at hxhigh
      obtain hxa | ⟨b, hb, hxb⟩ := hxhigh
      ·
        subst x
        exact ⟨⟨h₀, h₁⟩, Set.mem_add.2 ⟨a, h₂, 0, h₃, by simp⟩⟩
      ·
        subst x
        simp only [bs, mem_filter, mem_Ioc] at hb
        refine ⟨⟨Nat.add_pos_left h₀ b, ?_⟩, Set.mem_add.2 ⟨a, h₂, b, hb.2, rfl⟩⟩
        omega
  have hcard := card_le_card hunion
  rwa [card_union_of_disjoint hdisj, hhighcard] at hcard

/--
[schnirelmannCount_add_lower](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
@[path]
private lemma schnirelmannCount_add_lower_path
  {A B : Set ℕ} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] [DecidablePred (· ∈ A + B)]
-- given
  (h₀ : 0 ∈ A)
  (h₁ : 0 ∈ B)
  (n : ℕ) :
-- imply
  (schnirelmannCount A n : ℝ) + schnirelmannDensity B * ((n : ℝ) - schnirelmannCount A n) ≤
    schnirelmannCount (A + B) n := by
-- proof
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let sA := {x ∈ Icc 0 n | x ∈ A}
    have hsA : sA.Nonempty := ⟨0, by simp [sA, h₀]⟩
    let a := sA.max' hsA
    have ha_mem : a ∈ sA := sA.max'_mem hsA
    have ha_mem' :=
      mem_filter.mp (show a ∈ {x ∈ Icc 0 n | x ∈ A} by simpa [sA] using ha_mem)
    have han : a ≤ n := (Finset.mem_Icc.mp ha_mem'.1).2
    have haA : a ∈ A := ha_mem'.2
    have hmax : ∀ x ∈ A, x ≤ n → x ≤ a := by
      intro x hxA hxn
      apply sA.le_max' x
      simp [sA, hxA, hxn]
    if ha0 : a = 0 then
      have hcountA : schnirelmannCount A n = 0 := by
        dsimp [schnirelmannCount]
        rw [card_eq_zero, ← not_nonempty_iff_eq_empty]
        rintro ⟨x, hx⟩
        simp only [mem_filter, mem_Ioc] at hx
        have hxa := hmax x hx.2 hx.1.2
        omega
      have hmono := main (A := B) (B := A + B)
        (fun b hb ↦ Set.mem_add.2 ⟨0, h₀, b, hb, by simp⟩) n
      have hmono' : (schnirelmannCount B n : ℝ) ≤ schnirelmannCount (A + B) n := by
        exact_mod_cast hmono
      have hdensity := @schnirelmannDensity_mul_le_card_filter B _ n
      rw [hcountA]
      norm_num
      exact hdensity.trans hmono'
    else
      have ha : 0 < a := Nat.pos_of_ne_zero ha0
      have hpred : a - 1 < n := by omega
      have hind := ih (a - 1) hpred
      have hcountA := schnirelmannCount_eq_succ_of_max_path ha han haA hmax
      have hgrowth := schnirelmannCount_sumset_growth_path ha han haA h₁
      have hgrowth' :
        (schnirelmannCount (A + B) (a - 1) : ℝ) + schnirelmannCount B (n - a) + 1 ≤
          schnirelmannCount (A + B) n := by
        exact_mod_cast hgrowth
      have hdensity := @schnirelmannDensity_mul_le_card_filter B _ (n - a)
      change schnirelmannDensity B * ((n - a : ℕ) : ℝ) ≤
        (schnirelmannCount B (n - a) : ℝ) at hdensity
      rw [hcountA]
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ a)] at hind
      simp only [Nat.cast_one] at hind
      rw [Nat.cast_sub han] at hdensity
      calc
        _ = (schnirelmannCount A (a - 1) : ℝ) + 1 + schnirelmannDensity B * ((n : ℝ) - ((schnirelmannCount A (a - 1) : ℝ) + 1)) := by ring
        _ = (schnirelmannCount A (a - 1) : ℝ) + schnirelmannDensity B * ((a : ℝ) - 1 - schnirelmannCount A (a - 1)) + schnirelmannDensity B * ((n : ℝ) - a) + 1 := by ring
        _ ≤ (schnirelmannCount (A + B) (a - 1) : ℝ) + schnirelmannCount B (n - a) + 1 :=
          add_le_add (add_le_add hind hdensity) le_rfl
        _ ≤ schnirelmannCount (A + B) n := hgrowth'

/--
[_root_.schnirelmannDensity_add_lower_bound](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
@[path]
private lemma schnirelmannDensity_add_lower_bound_path
  {A B : Set ℕ} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] [DecidablePred (· ∈ A + B)]
-- given
  (h₀ : 0 ∈ A)
  (h₁ : 0 ∈ B) :
-- imply
  schnirelmannDensity A + schnirelmannDensity B - schnirelmannDensity A * schnirelmannDensity B ≤
    schnirelmannDensity (A + B) := by
-- proof
  rw [le_schnirelmannDensity_iff]
  intro n hn
  have hsum := schnirelmannCount_add_lower_path h₀ h₁ n
  have hAcount := @schnirelmannDensity_mul_le_card_filter A _ n
  have hB_le : schnirelmannDensity B ≤ 1 := schnirelmannDensity_le_one
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn)]
  dsimp [schnirelmannCount] at hsum hAcount ⊢
  nlinarith

/--
[schnirelmannSumset_zero_mem](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
@[path]
private lemma schnirelmannSumset_zero_mem_path
  {A : Set ℕ}
-- given
  (h₀ : 0 ∈ A)
  (h : ℕ) :
-- imply
  0 ∈ schnirelmannSumset A h := by
-- proof
  refine ⟨fun _ ↦ 0, fun _ ↦ h₀, ?_⟩
  simp

/--
[schnirelmannSumset_add](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
@[path]
private lemma schnirelmannSumset_add_path
-- given
  (A : Set ℕ)
  (h j : ℕ) :
-- imply
  schnirelmannSumset A h + schnirelmannSumset A j = schnirelmannSumset A (h + j) := by
-- proof
  ext n
  constructor
  ·
    rintro ⟨u, ⟨x, hxA, rfl⟩, v, ⟨y, hyA, rfl⟩, rfl⟩
    refine ⟨x ++ y, ?_, ?_⟩
    ·
      intro i
      refine Fin.addCases (motive := fun i ↦ (x ++ y) i ∈ A) ?_ ?_ i
      ·
        intro k
        simp only [HAppend.hAppend, Fin.append_left]
        exact hxA k
      ·
        intro k
        simp only [HAppend.hAppend, Fin.append_right]
        exact hyA k
    · simp only [Fin.sum_univ_add, HAppend.hAppend, Fin.append_left, Fin.append_right]
  ·
    rintro ⟨z, hzA, rfl⟩
    refine Set.mem_add.2 ⟨∑ i : Fin h, z (i.castAdd j), ?_,
      ∑ i : Fin j, z (i.natAdd h), ?_, (Fin.sum_univ_add z).symm⟩
    ·
      exact ⟨fun i ↦ z (i.castAdd j), fun i ↦ hzA _, rfl⟩
    ·
      exact ⟨fun i ↦ z (i.natAdd h), fun i ↦ hzA _, rfl⟩

/--
[schnirelmannSumset_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
@[path]
private lemma schnirelmannSumset_zero_path
-- given
  (A : Set ℕ) :
-- imply
  schnirelmannSumset A 0 = {0} := by
-- proof
  ext n
  simp [schnirelmannSumset]

/--
[schnirelmannSumset_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
@[path]
private lemma schnirelmannSumset_one_path
-- given
  (A : Set ℕ) :
-- imply
  schnirelmannSumset A 1 = A := by
-- proof
  ext n
  constructor
  ·
    rintro ⟨x, hx, rfl⟩
    simpa using hx 0
  ·
    intro hn
    refine ⟨fun _ ↦ n, fun _ ↦ hn, ?_⟩
    simp

/--
[schnirelmannSumset_density_compl_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
@[path]
private lemma schnirelmannSumset_density_compl_le_path
  {A : Set ℕ} [DecidablePred (· ∈ A)]
-- given
  (h₀ : 0 ∈ A)
  (h : ℕ) :
-- imply
  1 - @schnirelmannDensity (schnirelmannSumset A h)
    (fun x ↦ Classical.propDecidable (x ∈ schnirelmannSumset A h)) ≤
    (1 - schnirelmannDensity A) ^ h := by
-- proof
  induction h with
  | zero =>
    let _ : DecidablePred (· ∈ schnirelmannSumset A 0) :=
      fun x ↦ Classical.propDecidable (x ∈ schnirelmannSumset A 0)
    have hfinite : (schnirelmannSumset A 0).Finite := by
      simp [schnirelmannSumset_zero_path]
    have hz : schnirelmannDensity (schnirelmannSumset A 0) = 0 :=
      schnirelmannDensity_finite hfinite
    rw [hz]
    norm_num
  | succ h ih =>
    let _ : DecidablePred (· ∈ schnirelmannSumset A h) :=
      fun x ↦ Classical.propDecidable (x ∈ schnirelmannSumset A h)
    let _ : DecidablePred (· ∈ schnirelmannSumset A h + A) :=
      fun x ↦ Classical.propDecidable (x ∈ schnirelmannSumset A h + A)
    have hsuc : schnirelmannSumset A (h + 1) = schnirelmannSumset A h + A := by
      rw [← schnirelmannSumset_add_path A h 1, schnirelmannSumset_one_path A]
    rw [hsuc]
    have hadd := schnirelmannDensity_add_lower_bound_path
      (schnirelmannSumset_zero_mem_path h₀ h) h₀
    have hnonneg : 0 ≤ 1 - schnirelmannDensity A := by
      linarith [@schnirelmannDensity_le_one A _]
    calc
      _ ≤ (1 - schnirelmannDensity (schnirelmannSumset A h)) * (1 - schnirelmannDensity A) := by
        nlinarith
      _ ≤ (1 - schnirelmannDensity A) ^ h * (1 - schnirelmannDensity A) :=
        mul_le_mul_of_nonneg_right ih hnonneg
      _ = (1 - schnirelmannDensity A) ^ (h + 1) := (pow_succ _ _).symm

/--
[_root_.exists_additive_basis_of_pos_schnirelmannDensity](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
@[path]
private lemma exists_additive_basis_of_pos_schnirelmannDensity_path
  {A : Set ℕ} [DecidablePred (· ∈ A)]
-- given
  (h₀ : 0 ∈ A)
  (h₁ : schnirelmannDensity A > 0) :
-- imply
  ∃ h : ℕ, ∀ n : ℕ, ∃ x : Fin h → ℕ,
    (∀ i, x i ∈ A) ∧ n = ∑ i, x i := by
-- proof
  have hd_nonneg : 0 ≤ 1 - schnirelmannDensity A := by
    linarith [@schnirelmannDensity_le_one A _]
  have hd_lt_one : 1 - schnirelmannDensity A < 1 := by linarith
  obtain ⟨h, hh⟩ := exists_pow_lt_of_lt_one (K := ℝ) (x := (2 : ℝ)⁻¹)
    (by norm_num) hd_lt_one
  let S := schnirelmannSumset A h
  let _ : DecidablePred (· ∈ S) := fun x ↦ Classical.propDecidable (x ∈ S)
  let _ : DecidablePred (· ∈ S + S) := fun x ↦ Classical.propDecidable (x ∈ S + S)
  have hrec := schnirelmannSumset_density_compl_le_path h₀ h
  have hσS : (2 : ℝ)⁻¹ < schnirelmannDensity S := by
    dsimp [S]
    linarith [h₁]
  have hS0 : 0 ∈ S := schnirelmannSumset_zero_mem_path h₀ h
  have hcover : S + S = Set.univ :=
    add_eq_univ_of_one_le_schirelmannDensity_add_schnirelmannDensity hS0 hS0 (by linarith)
  refine ⟨h + h, fun n ↦ ?_⟩
  have hn : n ∈ S + S := by rw [hcover]; trivial
  have hn' : n ∈ schnirelmannSumset A (h + h) := by
    rwa [← schnirelmannSumset_add_path A h h]
  simpa [schnirelmannSumset] using hn'

/--
[schnirelmannCount_mono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
public abbrev MathlibExt.Combinatorics.Schnirelmann.schnirelmannCount_mono
  {A B : Set ℕ} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
-- given
  (h : A ⊆ B)
  (n : ℕ) :
-- imply
  schnirelmannCount A n ≤ schnirelmannCount B n :=
-- proof
  main h n

/--
[schnirelmannCount_eq_succ_of_max](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
public abbrev MathlibExt.Combinatorics.Schnirelmann.schnirelmannCount_eq_succ_of_max
  {A : Set ℕ} [DecidablePred (· ∈ A)]
  {a n : ℕ}
-- given
  (h₀ : a > 0)
  (h₁ : a ≤ n)
  (h₂ : a ∈ A)
  (h₃ : ∀ x ∈ A, x ≤ n → x ≤ a) :
-- imply
  schnirelmannCount A n = schnirelmannCount A (a - 1) + 1 :=
-- proof
  schnirelmannCount_eq_succ_of_max_path h₀ h₁ h₂ h₃

/--
[schnirelmannCount_sumset_growth](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
public abbrev MathlibExt.Combinatorics.Schnirelmann.schnirelmannCount_sumset_growth
  {A B : Set ℕ} [DecidablePred (· ∈ B)] [DecidablePred (· ∈ A + B)]
  {a n : ℕ}
-- given
  (h₀ : a > 0)
  (h₁ : a ≤ n)
  (h₂ : a ∈ A)
  (h₃ : 0 ∈ B) :
-- imply
  schnirelmannCount (A + B) (a - 1) + schnirelmannCount B (n - a) + 1 ≤
    schnirelmannCount (A + B) n :=
-- proof
  schnirelmannCount_sumset_growth_path h₀ h₁ h₂ h₃

/--
[schnirelmannCount_add_lower](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
public abbrev MathlibExt.Combinatorics.Schnirelmann.schnirelmannCount_add_lower
  {A B : Set ℕ} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] [DecidablePred (· ∈ A + B)]
-- given
  (h₀ : 0 ∈ A)
  (h₁ : 0 ∈ B)
  (n : ℕ) :
-- imply
  (schnirelmannCount A n : ℝ) + schnirelmannDensity B * ((n : ℝ) - schnirelmannCount A n) ≤
    schnirelmannCount (A + B) n :=
-- proof
  schnirelmannCount_add_lower_path h₀ h₁ n

/--
[_root_.schnirelmannDensity_add_lower_bound](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
public abbrev _root_.schnirelmannDensity_add_lower_bound
  {A B : Set ℕ} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] [DecidablePred (· ∈ A + B)]
-- given
  (h₀ : 0 ∈ A)
  (h₁ : 0 ∈ B) :
-- imply
  schnirelmannDensity A + schnirelmannDensity B - schnirelmannDensity A * schnirelmannDensity B ≤
    schnirelmannDensity (A + B) :=
-- proof
  schnirelmannDensity_add_lower_bound_path h₀ h₁

/--
[schnirelmannSumset_zero_mem](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
public abbrev MathlibExt.Combinatorics.Schnirelmann.schnirelmannSumset_zero_mem
  {A : Set ℕ}
-- given
  (h₀ : 0 ∈ A)
  (h : ℕ) :
-- imply
  0 ∈ schnirelmannSumset A h :=
-- proof
  schnirelmannSumset_zero_mem_path h₀ h

/--
[schnirelmannSumset_add](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
public abbrev MathlibExt.Combinatorics.Schnirelmann.schnirelmannSumset_add
-- given
  (A : Set ℕ)
  (h j : ℕ) :
-- imply
  schnirelmannSumset A h + schnirelmannSumset A j = schnirelmannSumset A (h + j) :=
-- proof
  schnirelmannSumset_add_path A h j

/--
[schnirelmannSumset_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
public abbrev MathlibExt.Combinatorics.Schnirelmann.schnirelmannSumset_zero
-- given
  (A : Set ℕ) :
-- imply
  schnirelmannSumset A 0 = {0} :=
-- proof
  schnirelmannSumset_zero_path A

/--
[schnirelmannSumset_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
public abbrev MathlibExt.Combinatorics.Schnirelmann.schnirelmannSumset_one
-- given
  (A : Set ℕ) :
-- imply
  schnirelmannSumset A 1 = A :=
-- proof
  schnirelmannSumset_one_path A

/--
[schnirelmannSumset_density_compl_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
public abbrev MathlibExt.Combinatorics.Schnirelmann.schnirelmannSumset_density_compl_le
  {A : Set ℕ} [DecidablePred (· ∈ A)]
-- given
  (h₀ : 0 ∈ A)
  (h : ℕ) :
-- imply
  1 - @schnirelmannDensity (schnirelmannSumset A h)
    (fun x ↦ Classical.propDecidable (x ∈ schnirelmannSumset A h)) ≤
    (1 - schnirelmannDensity A) ^ h :=
-- proof
  schnirelmannSumset_density_compl_le_path h₀ h

/--
[_root_.exists_additive_basis_of_pos_schnirelmannDensity](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Schnirelmann.lean)
-/
public abbrev _root_.exists_additive_basis_of_pos_schnirelmannDensity
  {A : Set ℕ} [DecidablePred (· ∈ A)]
-- given
  (h₀ : 0 ∈ A)
  (h₁ : schnirelmannDensity A > 0) :
-- imply
  ∃ h : ℕ, ∀ n : ℕ, ∃ x : Fin h → ℕ,
    (∀ i, x i ∈ A) ∧ n = ∑ i, x i :=
-- proof
  exists_additive_basis_of_pos_schnirelmannDensity_path h₀ h₁


-- created on 2026-10-20
-- updated on 2026-12-19
