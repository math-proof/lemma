module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.DigitalBinomialTheorem
open scoped BigOperators
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[binDigitSum_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
@[path]
private lemma main
  :
-- imply
  binDigitSum 0 = 0 := by
-- proof
  simp [binDigitSum, Nat.digits_zero]


/--
[binDigitSum_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
public abbrev MetaMathlibExt.binDigitSum_zero := @_root_.main


/--
[binDigitSum_rec](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
@[path]
private lemma binDigitSum_rec_path (n : ℕ) (hn : n ≠ 0) :
  binDigitSum n = n % 2 + binDigitSum (n / 2) := by
  unfold binDigitSum
  rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn), List.sum_cons]


/--
[binDigitSum_rec](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
public abbrev MetaMathlibExt.binDigitSum_rec := @_root_.binDigitSum_rec_path


/--
[binDigitSum_two_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
@[path]
private lemma binDigitSum_two_mul_path
  {k : ℕ} :
-- imply
  binDigitSum (2 * k) = binDigitSum k := by
-- proof
  obtain rfl | hk := eq_or_ne k 0
  · simp
  · rw [binDigitSum_rec_path _ (by omega), show (2 * k) % 2 = 0 by omega,
    show (2 * k) / 2 = k by omega, Nat.zero_add]


/--
[binDigitSum_two_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
public abbrev MetaMathlibExt.binDigitSum_two_mul := @_root_.binDigitSum_two_mul_path


/--
[binDigitSum_two_mul_add_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
@[path]
private lemma binDigitSum_two_mul_add_one_path
  {k : ℕ} :
-- imply
  binDigitSum (2 * k + 1) = binDigitSum k + 1 := by
-- proof
  rw [binDigitSum_rec_path _ (by omega), show (2 * k + 1) % 2 = 1 by omega,
    show (2 * k + 1) / 2 = k by omega]
  omega


/--
[binDigitSum_two_mul_add_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
public abbrev MetaMathlibExt.binDigitSum_two_mul_add_one := @_root_.binDigitSum_two_mul_add_one_path


/--
[binDigitSum_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
@[path]
private lemma binDigitSum_one_path
  :
-- imply
  binDigitSum 1 = 1 := by
-- proof
  simpa using binDigitSum_two_mul_add_one_path 0


/--
[binDigitSum_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
public abbrev MetaMathlibExt.binDigitSum_one := @_root_.binDigitSum_one_path


/--
[binDigitSum_succ_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
@[path]
private lemma binDigitSum_succ_le_path (u : ℕ) :
  binDigitSum (u + 1) ≤ binDigitSum u + 1 := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    obtain ⟨t, rfl | rfl⟩ : ∃ t, u = 2 * t ∨ u = 2 * t + 1 := ⟨u / 2, by omega⟩
    · rw [binDigitSum_two_mul_add_one_path, binDigitSum_two_mul_path]
    · have he : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
      rw [he, binDigitSum_two_mul_path, binDigitSum_two_mul_add_one_path]
      have iht := ih t (by omega)
      omega


/--
[binDigitSum_succ_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
public abbrev MetaMathlibExt.binDigitSum_succ_le := @_root_.binDigitSum_succ_le_path


/--
[binDigitSum_add_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
@[path]
private lemma binDigitSum_add_le_path (n a b : ℕ) (hab : a + b = n) :
  binDigitSum n ≤ binDigitSum a + binDigitSum b := by
  revert a b hab
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hab
    obtain hn0 | hn0 := eq_or_ne n 0
    · subst hn0
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      simp [main]
    · obtain ⟨r, rfl | rfl⟩ : ∃ t, a = 2 * t ∨ a = 2 * t + 1 := ⟨a / 2, by omega⟩
      · obtain ⟨t, rfl | rfl⟩ : ∃ t, b = 2 * t ∨ b = 2 * t + 1 := ⟨b / 2, by omega⟩
        · subst hab
          have hn : 2 * r + 2 * t = 2 * (r + t) := by omega
          rw [hn, binDigitSum_two_mul_path, binDigitSum_two_mul_path, binDigitSum_two_mul_path]
          exact ih _ (by omega) _ _ rfl
        · subst hab
          have hn : 2 * r + (2 * t + 1) = 2 * (r + t) + 1 := by omega
          rw [hn, binDigitSum_two_mul_add_one_path, binDigitSum_two_mul_path,
            binDigitSum_two_mul_add_one_path]
          have h := ih (r + t) (by omega) r t rfl
          omega
      · obtain ⟨t, rfl | rfl⟩ : ∃ t, b = 2 * t ∨ b = 2 * t + 1 := ⟨b / 2, by omega⟩
        · subst hab
          have hn : (2 * r + 1) + 2 * t = 2 * (r + t) + 1 := by omega
          rw [hn, binDigitSum_two_mul_add_one_path, binDigitSum_two_mul_add_one_path,
            binDigitSum_two_mul_path]
          have h := ih (r + t) (by omega) r t rfl
          omega
        · subst hab
          have hn : (2 * r + 1) + (2 * t + 1) = 2 * (r + t + 1) := by omega
          rw [hn, binDigitSum_two_mul_path, binDigitSum_two_mul_add_one_path,
            binDigitSum_two_mul_add_one_path]
          have h := ih (r + t) (by omega) r t rfl
          have hs := binDigitSum_succ_le_path (r + t)
          omega


/--
[binDigitSum_add_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
public abbrev MetaMathlibExt.binDigitSum_add_le := @_root_.binDigitSum_add_le_path


/--
[transfer_even](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
@[path]
private lemma transfer_even_path (k j : ℕ) (hjk : j ≤ k) :
  (binDigitSum (2 * j) + binDigitSum (2 * k - 2 * j) = binDigitSum (2 * k)) ↔
  (binDigitSum j + binDigitSum (k - j) = binDigitSum k) := by
  have hsub : 2 * k - 2 * j = 2 * (k - j) := by omega
  rw [binDigitSum_two_mul_path, hsub, binDigitSum_two_mul_path, binDigitSum_two_mul_path]


/--
[transfer_even](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
public abbrev MetaMathlibExt.transfer_even := @_root_.transfer_even_path


/--
[transfer_odd_lo](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
@[path]
private lemma transfer_odd_lo_path (k j : ℕ) (hjk : j ≤ k) :
  (binDigitSum (2 * j) + binDigitSum (2 * k + 1 - 2 * j) =
    binDigitSum (2 * k + 1)) ↔
  (binDigitSum j + binDigitSum (k - j) = binDigitSum k) := by
  have hsub : 2 * k + 1 - 2 * j = 2 * (k - j) + 1 := by omega
  rw [binDigitSum_two_mul_path, hsub, binDigitSum_two_mul_add_one_path,
    binDigitSum_two_mul_add_one_path]
  constructor <;> intro h <;> omega


/--
[transfer_odd_lo](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
public abbrev MetaMathlibExt.transfer_odd_lo := @_root_.transfer_odd_lo_path


/--
[transfer_odd_hi](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
@[path]
private lemma transfer_odd_hi_path (k j : ℕ) (hjk : j ≤ k) :
  (binDigitSum (2 * j + 1) + binDigitSum (2 * k + 1 - (2 * j + 1)) =
    binDigitSum (2 * k + 1)) ↔
  (binDigitSum j + binDigitSum (k - j) = binDigitSum k) := by
  have hsub : 2 * k + 1 - (2 * j + 1) = 2 * (k - j) := by omega
  rw [binDigitSum_two_mul_add_one_path, hsub, binDigitSum_two_mul_path,
    binDigitSum_two_mul_add_one_path]
  constructor <;> intro h <;> omega


/--
[transfer_odd_hi](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
public abbrev MetaMathlibExt.transfer_odd_hi := @_root_.transfer_odd_hi_path


/--
[odd_not_mem_even](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
@[path]
private lemma odd_not_mem_even_path (k m : ℕ) (hm : m ≤ 2 * k) (hodd : Odd m) :
  ¬ (binDigitSum m + binDigitSum (2 * k - m) = binDigitSum (2 * k)) := by
  obtain ⟨r, rfl⟩ := hodd
  have h1 : binDigitSum (2 * r + 1) = binDigitSum r + 1 :=
    binDigitSum_two_mul_add_one_path r
  have hsub : 2 * k - (2 * r + 1) = 2 * (k - r - 1) + 1 := by omega
  have h2 : binDigitSum (2 * k - (2 * r + 1)) = binDigitSum (k - r - 1) + 1 := by
    rw [hsub, binDigitSum_two_mul_add_one_path]
  have h3 : binDigitSum (2 * k) = binDigitSum k := binDigitSum_two_mul_path k
  have hsplit : r + ((k - r - 1) + 1) = k := by omega
  have hle := binDigitSum_add_le_path k r ((k - r - 1) + 1) hsplit
  have hs := binDigitSum_succ_le_path (k - r - 1)
  rw [h1, h2, h3]
  intro hcon
  omega


/--
[odd_not_mem_even](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
public abbrev MetaMathlibExt.odd_not_mem_even := @_root_.odd_not_mem_even_path


/--
[digital_binomial_theorem_general](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
@[path]
private lemma digital_binomial_theorem_general_path
  [CommSemiring R]
  {n : ℕ}
  {x y : R} :
-- imply
  (x + y) ^ binDigitSum n =
    ∑ m ∈ Finset.filter
    (fun m => binDigitSum m + binDigitSum (n - m) = binDigitSum n)
    (Finset.range (n + 1)),
    x ^ binDigitSum m * y ^ binDigitSum (n - m) := by
-- proof
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain rfl | hn0 := eq_or_ne n 0
    · rw [main, pow_zero]
      have hset : Finset.filter
        (fun m => binDigitSum m + binDigitSum (0 - m) = 0)
        (Finset.range (0 + 1)) = {0} := by decide
      rw [hset, Finset.sum_singleton]
      simp [main]
    · obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
      · -- even case: doubling reindexes the carry-free set for `k`
        have ihk := ih k (by omega)
        have hpow : (x + y) ^ binDigitSum (2 * k) = (x + y) ^ binDigitSum k := by
          rw [binDigitSum_two_mul_path]
        rw [hpow, ihk]
        apply Finset.sum_bij (fun j _ => 2 * j)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
          obtain ⟨hjmem, hjcond⟩ := hj
          refine ⟨by omega, ?_⟩
          show binDigitSum (2 * j) + binDigitSum (2 * k - 2 * j) =
            binDigitSum (2 * k)
          exact (transfer_even_path k j (by omega)).mpr hjcond
        · intro a₁ _ a₂ _ h
          have h2 : 2 * a₁ = 2 * a₂ := h
          omega
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_range] at hm
          obtain ⟨hmem, hmcond⟩ := hm
          have heven : Even m := by
            by_contra hcon
            rw [Nat.not_even_iff_odd] at hcon
            exact odd_not_mem_even_path k m (by omega) hcon hmcond
          obtain ⟨j, rfl⟩ := even_iff_two_dvd.mp heven
          exact ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega),
              (transfer_even_path k j (by omega)).mp hmcond⟩, rfl⟩
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj
          obtain ⟨hjmem, hjcond⟩ := hj
          have hsub : 2 * k - 2 * j = 2 * (k - j) := by omega
          change x ^ binDigitSum j * y ^ binDigitSum (k - j) =
            x ^ binDigitSum (2 * j) * y ^ binDigitSum (2 * k - 2 * j)
          rw [binDigitSum_two_mul_path, hsub, binDigitSum_two_mul_path]
      · -- odd case: split into even and odd `m`, each copy gives the sum for `k`
        have ihk := ih k (by omega)
        have hpow : (x + y) ^ binDigitSum (2 * k + 1) =
          (x + y) ^ binDigitSum k * (x + y) := by
          rw [binDigitSum_two_mul_add_one_path, pow_succ]
        rw [hpow]
        have hsplit : Finset.filter
          (fun m => binDigitSum m + binDigitSum (2 * k + 1 - m) =
            binDigitSum (2 * k + 1))
          (Finset.range (2 * k + 1 + 1)) =
          Finset.image (fun j => 2 * j)
            (Finset.filter
              (fun m => binDigitSum m + binDigitSum (k - m) = binDigitSum k)
              (Finset.range (k + 1))) ∪
          Finset.image (fun j => 2 * j + 1)
            (Finset.filter
              (fun m => binDigitSum m + binDigitSum (k - m) = binDigitSum k)
              (Finset.range (k + 1))) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union,
            Finset.mem_image]
          constructor
          · rintro ⟨hmem, hmcond⟩
            obtain ⟨j, rfl | rfl⟩ : ∃ t, m = 2 * t ∨ m = 2 * t + 1 :=
              ⟨m / 2, by omega⟩
            · left
              exact ⟨j, ⟨by omega, (transfer_odd_lo_path k j (by omega)).mp hmcond⟩,
                rfl⟩
            · right
              exact ⟨j, ⟨by omega, (transfer_odd_hi_path k j (by omega)).mp hmcond⟩,
                rfl⟩
          · rintro (⟨j, ⟨hjmem, hjcond⟩, rfl⟩ | ⟨j, ⟨hjmem, hjcond⟩, rfl⟩)
            · exact ⟨by omega, (transfer_odd_lo_path k j (by omega)).mpr hjcond⟩
            · exact ⟨by omega, (transfer_odd_hi_path k j (by omega)).mpr hjcond⟩
        have hdisj : Disjoint
          (Finset.image (fun j => 2 * j)
            (Finset.filter
              (fun m => binDigitSum m + binDigitSum (k - m) = binDigitSum k)
              (Finset.range (k + 1))))
          (Finset.image (fun j => 2 * j + 1)
            (Finset.filter
              (fun m => binDigitSum m + binDigitSum (k - m) = binDigitSum k)
              (Finset.range (k + 1)))) := by
          rw [Finset.disjoint_left]
          intro m hm1 hm2
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm1
          obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hm2
          have ht2 : 2 * t + 1 = 2 * j := ht
          omega
        have hinj1 : Set.InjOn (fun j => 2 * j)
          ↑(Finset.filter
            (fun m => binDigitSum m + binDigitSum (k - m) = binDigitSum k)
            (Finset.range (k + 1))) := by
          intro a _ b _ h
          have h2 : 2 * a = 2 * b := h
          omega
        have hinj2 : Set.InjOn (fun j => 2 * j + 1)
          ↑(Finset.filter
            (fun m => binDigitSum m + binDigitSum (k - m) = binDigitSum k)
            (Finset.range (k + 1))) := by
          intro a _ b _ h
          have h2 : 2 * a + 1 = 2 * b + 1 := h
          omega
        have hE : (∑ m ∈ Finset.image (fun j => 2 * j)
          (Finset.filter
            (fun m => binDigitSum m + binDigitSum (k - m) = binDigitSum k)
            (Finset.range (k + 1))),
          x ^ binDigitSum m * y ^ binDigitSum (2 * k + 1 - m)) =
          (∑ j ∈ Finset.filter
            (fun m => binDigitSum m + binDigitSum (k - m) = binDigitSum k)
            (Finset.range (k + 1)),
            x ^ binDigitSum j * y ^ binDigitSum (k - j)) * y := by
          rw [Finset.sum_image hinj1, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj
          obtain ⟨hjmem, hjcond⟩ := hj
          have hsub : 2 * k + 1 - 2 * j = 2 * (k - j) + 1 := by omega
          change x ^ binDigitSum (2 * j) * y ^ binDigitSum (2 * k + 1 - 2 * j) =
            x ^ binDigitSum j * y ^ binDigitSum (k - j) * y
          rw [binDigitSum_two_mul_path, hsub, binDigitSum_two_mul_add_one_path, pow_succ]
          ring
        have hO : (∑ m ∈ Finset.image (fun j => 2 * j + 1)
          (Finset.filter
            (fun m => binDigitSum m + binDigitSum (k - m) = binDigitSum k)
            (Finset.range (k + 1))),
          x ^ binDigitSum m * y ^ binDigitSum (2 * k + 1 - m)) =
          x * (∑ j ∈ Finset.filter
            (fun m => binDigitSum m + binDigitSum (k - m) = binDigitSum k)
            (Finset.range (k + 1)),
            x ^ binDigitSum j * y ^ binDigitSum (k - j)) := by
          rw [Finset.sum_image hinj2, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj
          obtain ⟨hjmem, hjcond⟩ := hj
          have hsub : 2 * k + 1 - (2 * j + 1) = 2 * (k - j) := by omega
          change x ^ binDigitSum (2 * j + 1) * y ^ binDigitSum (2 * k + 1 - (2 * j + 1)) =
            x * (x ^ binDigitSum j * y ^ binDigitSum (k - j))
          rw [binDigitSum_two_mul_add_one_path, hsub, binDigitSum_two_mul_path, pow_succ']
          ring
        rw [hsplit, Finset.sum_union hdisj, hE, hO, ihk]
        ring


/--
[digital_binomial_theorem_general](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
public abbrev MetaMathlibExt.digital_binomial_theorem_general := @_root_.digital_binomial_theorem_general_path


/--
[digital_binomial_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DigitalBinomialTheorem.lean)
-/
@[path]
private lemma digital_binomial_theorem_path
  [CommRing R]
  {n : ℕ}
  {x y : R} :
-- imply
  (x + y) ^ binDigitSum n =
    ∑ m ∈ Finset.filter
    (fun m => binDigitSum m + binDigitSum (n - m) = binDigitSum n)
    (Finset.range (n + 1)),
    x ^ binDigitSum m * y ^ binDigitSum (n - m) :=
-- proof
  digital_binomial_theorem_general_path n x y


-- created on 2026-10-20
-- updated on 2026-12-30