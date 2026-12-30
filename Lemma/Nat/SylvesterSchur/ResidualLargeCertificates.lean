module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.SylvesterSchur.ResidualLargeCertificates
open Nat Nat.SylvesterSchur Nat.SylvesterSchur.Internal
open Finset Nat
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[prime_mem_smallSievePrimes_of_le_twenty_nine](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma main {p : ℕ}
  (hp : p.Prime) (hp29 : p ≤ 29) :
  p ∈ smallSievePrimes := by
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p <;> try norm_num [Nat.Prime] at hp <;> norm_num [smallSievePrimes]


/--
[prime_mem_smallSievePrimes_of_le_twenty_nine](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.prime_mem_smallSievePrimes_of_le_twenty_nine := @_root_.main


/--
[prime_coprime_smallSieveProduct_of_twenty_nine_lt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma prime_coprime_smallSieveProduct_of_twenty_nine_lt_path {p : ℕ}
  (hp : p.Prime) (hp29 : 29 < p) :
  Nat.Coprime smallSieveProduct p := by
  have hfac : Nat.Coprime (Nat.factorial 29) p := (hp.coprime_factorial_of_lt hp29).symm
  have hdiv : smallSieveProduct ∣ Nat.factorial 29 := by
    norm_num [smallSieveProduct, Nat.factorial]
  exact hfac.of_dvd_left hdiv


/--
[prime_coprime_smallSieveProduct_of_twenty_nine_lt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.prime_coprime_smallSieveProduct_of_twenty_nine_lt := @_root_.prime_coprime_smallSieveProduct_of_twenty_nine_lt_path


/--
[primeCounting_le_small_sieve](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma primeCounting_le_small_sieve_path (n : ℕ) :
  Nat.primeCounting n ≤ smallSievePrimes.card + (factorialSieveCandidates n).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  let counted := (Finset.range (n + 1)).filter Nat.Prime
  have hsubset : counted ⊆ smallSievePrimes ∪ factorialSieveCandidates n := by
    intro p hp
    have hp_mem_range : p ∈ Finset.range (n + 1) := (Finset.mem_filter.mp hp).1
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    by_cases hp29 : p ≤ 29
    · exact Finset.mem_union_left _
        (main hpr hp29)
    · exact Finset.mem_union_right _ <| Finset.mem_filter.mpr ⟨hp_mem_range, hpr.ne_one,
        prime_coprime_smallSieveProduct_of_twenty_nine_lt_path hpr (by omega)⟩
  exact (Finset.card_le_card hsubset).trans (Finset.card_union_le _ _)


/--
[primeCounting_le_small_sieve](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.primeCounting_le_small_sieve := @_root_.primeCounting_le_small_sieve_path


/--
[primeCounting_le_of_factorial_sieve_card](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma primeCounting_le_of_factorial_sieve_card_path {n c B : ℕ}
  (hcard : (factorialSieveCandidates n).card = c)
  (hbound : smallSievePrimes.card + c ≤ B) :
  Nat.primeCounting n ≤ B := by
  exact (primeCounting_le_small_sieve_path n).trans (by rw [hcard]; exact hbound)


/--
[primeCounting_le_of_factorial_sieve_card](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.primeCounting_le_of_factorial_sieve_card := @_root_.primeCounting_le_of_factorial_sieve_card_path


/--
[card_finsetUnionList_le_cardSum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma card_finsetUnionList_le_cardSum_path (l : List (Finset ℕ)) :
  (finsetUnionList l).card ≤ finsetCardSum l := by
  induction l with
  | nil => simp [finsetUnionList, finsetCardSum]
  | cons s ss ih =>
    exact (Finset.card_union_le s (finsetUnionList ss)).trans
      (Nat.add_le_add_left ih s.card)


/--
[card_finsetUnionList_le_cardSum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.card_finsetUnionList_le_cardSum := @_root_.card_finsetUnionList_le_cardSum_path


/--
[factorialSieveCandidates_card_le_of_chunks](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma factorialSieveCandidates_card_le_of_chunks_path {n B : ℕ}
  {chunks : List (Finset ℕ)} (hcover : factorialSieveCandidates n ⊆ finsetUnionList chunks)
  (hcard : finsetCardSum chunks ≤ B) :
  (factorialSieveCandidates n).card ≤ B :=
  (Finset.card_le_card hcover).trans ((card_finsetUnionList_le_cardSum_path chunks).trans hcard)


/--
[factorialSieveCandidates_card_le_of_chunks](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.factorialSieveCandidates_card_le_of_chunks := @_root_.factorialSieveCandidates_card_le_of_chunks_path


/--
[mem_finsetUnionList_sieveChunksOfBounds](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma mem_finsetUnionList_sieveChunksOfBounds_path {bounds : List (ℕ × ℕ)}
  {b : ℕ × ℕ} {m : ℕ} (hb : b ∈ bounds)
  (hmprop : m ≠ 1 ∧ Nat.Coprime smallSieveProduct m) (hlo : b.1 ≤ m)
  (hhi : m ≤ b.2) :
  m ∈ finsetUnionList (sieveChunksOfBounds bounds) := by
  induction bounds with
  | nil => simp at hb
  | cons c cs ih =>
    rw [List.mem_cons] at hb
    change m ∈ sieveChunk c.1 c.2 ∪ finsetUnionList (sieveChunksOfBounds cs)
    rw [Finset.mem_union]
    obtain hbc | hb := hb
    · subst c
      left
      rw [sieveChunk, Finset.mem_filter]
      exact ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hmprop⟩
    · right
      exact ih hb


/--
[mem_finsetUnionList_sieveChunksOfBounds](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.mem_finsetUnionList_sieveChunksOfBounds := @_root_.mem_finsetUnionList_sieveChunksOfBounds_path


/--
[factorialSieveCandidates_subset_sieveChunksOfBounds](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma factorialSieveCandidates_subset_sieveChunksOfBounds_path {n : ℕ}
  {bounds : List (ℕ × ℕ)}
  (hcover : ∀ {m : ℕ}, m ≤ n → ∃ b ∈ bounds, b.1 ≤ m ∧ m ≤ b.2) :
  factorialSieveCandidates n ⊆ finsetUnionList (sieveChunksOfBounds bounds) := by
  intro m hm
  have hm_range : m ∈ Finset.range (n + 1) := (Finset.mem_filter.mp hm).1
  have hmle : m ≤ n := by
    simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_range)
  have hmprop : m ≠ 1 ∧ Nat.Coprime smallSieveProduct m := (Finset.mem_filter.mp hm).2
  obtain ⟨b, hb, hblo, hbhi⟩ := hcover hmle
  exact mem_finsetUnionList_sieveChunksOfBounds_path hb hmprop hblo hbhi


/--
[factorialSieveCandidates_subset_sieveChunksOfBounds](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.factorialSieveCandidates_subset_sieveChunksOfBounds := @_root_.factorialSieveCandidates_subset_sieveChunksOfBounds_path


/--
[sieveChunk_card_le_0_99](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma sieveChunk_card_le_0_99_path : (sieveChunk 0 99).card ≤ 15 := by decide


/--
[sieveChunk_card_le_0_99](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.sieveChunk_card_le_0_99 := @_root_.sieveChunk_card_le_0_99_path


/--
[sieveChunk_card_le_100_199](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma sieveChunk_card_le_100_199_path : (sieveChunk 100 199).card ≤ 21 := by decide


/--
[sieveChunk_card_le_100_199](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.sieveChunk_card_le_100_199 := @_root_.sieveChunk_card_le_100_199_path


/--
[sieveChunk_card_le_200_299](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma sieveChunk_card_le_200_299_path : (sieveChunk 200 299).card ≤ 16 := by decide


/--
[sieveChunk_card_le_200_299](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.sieveChunk_card_le_200_299 := @_root_.sieveChunk_card_le_200_299_path


/--
[sieveChunk_card_le_300_399](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma sieveChunk_card_le_300_399_path : (sieveChunk 300 399).card ≤ 16 := by decide


/--
[sieveChunk_card_le_300_399](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.sieveChunk_card_le_300_399 := @_root_.sieveChunk_card_le_300_399_path


/--
[sieveChunk_card_le_400_499](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma sieveChunk_card_le_400_499_path : (sieveChunk 400 499).card ≤ 17 := by decide


/--
[sieveChunk_card_le_400_499](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.sieveChunk_card_le_400_499 := @_root_.sieveChunk_card_le_400_499_path


/--
[sieveChunk_card_le_500_509](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma sieveChunk_card_le_500_509_path : (sieveChunk 500 509).card ≤ 2 := by decide


/--
[sieveChunk_card_le_500_509](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.sieveChunk_card_le_500_509 := @_root_.sieveChunk_card_le_500_509_path


/--
[sieveChunk_card_le_500_599](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma sieveChunk_card_le_500_599_path : (sieveChunk 500 599).card ≤ 14 := by decide


/--
[sieveChunk_card_le_500_599](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.sieveChunk_card_le_500_599 := @_root_.sieveChunk_card_le_500_599_path


/--
[sieveChunk_card_le_600_699](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma sieveChunk_card_le_600_699_path : (sieveChunk 600 699).card ≤ 16 := by decide


/--
[sieveChunk_card_le_600_699](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.sieveChunk_card_le_600_699 := @_root_.sieveChunk_card_le_600_699_path


/--
[sieveChunk_card_le_700_715](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma sieveChunk_card_le_700_715_path : (sieveChunk 700 715).card ≤ 2 := by decide


/--
[sieveChunk_card_le_700_715](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.sieveChunk_card_le_700_715 := @_root_.sieveChunk_card_le_700_715_path


/--
[sieveChunk_card_le_700_799](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma sieveChunk_card_le_700_799_path : (sieveChunk 700 799).card ≤ 14 := by decide


/--
[sieveChunk_card_le_700_799](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.sieveChunk_card_le_700_799 := @_root_.sieveChunk_card_le_700_799_path


/--
[sieveChunk_card_le_800_855](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma sieveChunk_card_le_800_855_path : (sieveChunk 800 855).card ≤ 8 := by decide


/--
[sieveChunk_card_le_800_855](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.sieveChunk_card_le_800_855 := @_root_.sieveChunk_card_le_800_855_path


/--
[sieveChunk_card_le_800_899](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma sieveChunk_card_le_800_899_path : (sieveChunk 800 899).card ≤ 15 := by decide


/--
[sieveChunk_card_le_800_899](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.sieveChunk_card_le_800_899 := @_root_.sieveChunk_card_le_800_899_path


/--
[sieveChunk_card_le_900_917](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma sieveChunk_card_le_900_917_path : (sieveChunk 900 917).card ≤ 2 := by decide


/--
[sieveChunk_card_le_900_917](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.sieveChunk_card_le_900_917 := @_root_.sieveChunk_card_le_900_917_path


/--
[sieveChunk_card_le_900_940](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma sieveChunk_card_le_900_940_path : (sieveChunk 900 940).card ≤ 5 := by decide


/--
[sieveChunk_card_le_900_940](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.sieveChunk_card_le_900_940 := @_root_.sieveChunk_card_le_900_940_path


/--
[sieveChunk_card_le_900_944](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma sieveChunk_card_le_900_944_path : (sieveChunk 900 944).card ≤ 6 := by decide


/--
[primeCounting_le_75](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
below packages the table as a single mathematical estimate. -/


/--
[sieveChunk_card_le_900_944](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.sieveChunk_card_le_900_944 := @_root_.sieveChunk_card_le_900_944_path
@[path]
private lemma primeCounting_le_75_path : Nat.primeCounting 75 ≤ 21 :=
  primeCounting_le_of_factorial_sieve_card_path (c := 11) (by decide) (by decide)


public abbrev Nat.SylvesterSchur.Internal.primeCounting_le_75 := @_root_.primeCounting_le_75_path


/--
[primeCounting_le_157](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma primeCounting_le_157_path : Nat.primeCounting 157 ≤ 37 :=
  primeCounting_le_of_factorial_sieve_card_path (c := 27) (by decide) (by decide)


/--
[primeCounting_le_157](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.primeCounting_le_157 := @_root_.primeCounting_le_157_path


/--
[primeCounting_le_309](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma primeCounting_le_309_path : Nat.primeCounting 309 ≤ 63 :=
  primeCounting_le_of_factorial_sieve_card_path (c := 53) (by decide) (by decide)


/--
[primeCounting_le_309](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.primeCounting_le_309 := @_root_.primeCounting_le_309_path


/--
[factorialSieveCandidates_subset_sieveChunks509](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma factorialSieveCandidates_subset_sieveChunks509_path :
  factorialSieveCandidates 509 ⊆ finsetUnionList sieveChunks509 := by
  exact factorialSieveCandidates_subset_sieveChunksOfBounds_path (bounds := sieveBounds509) <| by
    intro m hm
    simp [sieveBounds509]
    omega


/--
[factorialSieveCandidates_subset_sieveChunks509](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.factorialSieveCandidates_subset_sieveChunks509 := @_root_.factorialSieveCandidates_subset_sieveChunks509_path


/--
[factorialSieveCandidates_card_le_509](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma factorialSieveCandidates_card_le_509_path :
  (factorialSieveCandidates 509).card ≤ 87 :=
  factorialSieveCandidates_card_le_of_chunks_path factorialSieveCandidates_subset_sieveChunks509_path <| by
    have h0 := sieveChunk_card_le_0_99_path
    have h1 := sieveChunk_card_le_100_199_path
    have h2 := sieveChunk_card_le_200_299_path
    have h3 := sieveChunk_card_le_300_399_path
    have h4 := sieveChunk_card_le_400_499_path
    have h5 := sieveChunk_card_le_500_509_path
    simp [sieveChunks509, sieveChunksOfBounds, sieveBounds509, finsetCardSum]
    omega


/--
[factorialSieveCandidates_card_le_509](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.factorialSieveCandidates_card_le_509 := @_root_.factorialSieveCandidates_card_le_509_path


/--
[primeCounting_le_509](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma primeCounting_le_509_path : Nat.primeCounting 509 ≤ 97 :=
  (primeCounting_le_small_sieve_path 509).trans <| by
    have hsmall : smallSievePrimes.card = 10 := by decide
    have hcard := factorialSieveCandidates_card_le_509_path
    omega


/--
[primeCounting_le_509](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.primeCounting_le_509 := @_root_.primeCounting_le_509_path


/--
[factorialSieveCandidates_subset_sieveChunks715](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma factorialSieveCandidates_subset_sieveChunks715_path :
  factorialSieveCandidates 715 ⊆ finsetUnionList sieveChunks715 := by
  exact factorialSieveCandidates_subset_sieveChunksOfBounds_path (bounds := sieveBounds715) <| by
    intro m hm
    simp [sieveBounds715]
    omega


/--
[factorialSieveCandidates_subset_sieveChunks715](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.factorialSieveCandidates_subset_sieveChunks715 := @_root_.factorialSieveCandidates_subset_sieveChunks715_path


/--
[factorialSieveCandidates_card_le_715](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma factorialSieveCandidates_card_le_715_path :
  (factorialSieveCandidates 715).card ≤ 117 :=
  factorialSieveCandidates_card_le_of_chunks_path factorialSieveCandidates_subset_sieveChunks715_path <| by
    have h0 := sieveChunk_card_le_0_99_path
    have h1 := sieveChunk_card_le_100_199_path
    have h2 := sieveChunk_card_le_200_299_path
    have h3 := sieveChunk_card_le_300_399_path
    have h4 := sieveChunk_card_le_400_499_path
    have h5 := sieveChunk_card_le_500_599_path
    have h6 := sieveChunk_card_le_600_699_path
    have h7 := sieveChunk_card_le_700_715_path
    simp [sieveChunks715, sieveChunksOfBounds, sieveBounds715, finsetCardSum]
    omega


/--
[factorialSieveCandidates_card_le_715](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.factorialSieveCandidates_card_le_715 := @_root_.factorialSieveCandidates_card_le_715_path


/--
[primeCounting_le_715](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma primeCounting_le_715_path : Nat.primeCounting 715 ≤ 127 :=
  (primeCounting_le_small_sieve_path 715).trans <| by
    have hsmall : smallSievePrimes.card = 10 := by decide
    have hcard := factorialSieveCandidates_card_le_715_path
    omega


/--
[primeCounting_le_715](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.primeCounting_le_715 := @_root_.primeCounting_le_715_path


/--
[factorialSieveCandidates_subset_sieveChunks855](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma factorialSieveCandidates_subset_sieveChunks855_path :
  factorialSieveCandidates 855 ⊆ finsetUnionList sieveChunks855 := by
  exact factorialSieveCandidates_subset_sieveChunksOfBounds_path (bounds := sieveBounds855) <| by
    intro m hm
    simp [sieveBounds855]
    omega


/--
[factorialSieveCandidates_subset_sieveChunks855](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.factorialSieveCandidates_subset_sieveChunks855 := @_root_.factorialSieveCandidates_subset_sieveChunks855_path


/--
[factorialSieveCandidates_card_le_855](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma factorialSieveCandidates_card_le_855_path :
  (factorialSieveCandidates 855).card ≤ 137 :=
  factorialSieveCandidates_card_le_of_chunks_path factorialSieveCandidates_subset_sieveChunks855_path <| by
    have h0 := sieveChunk_card_le_0_99_path
    have h1 := sieveChunk_card_le_100_199_path
    have h2 := sieveChunk_card_le_200_299_path
    have h3 := sieveChunk_card_le_300_399_path
    have h4 := sieveChunk_card_le_400_499_path
    have h5 := sieveChunk_card_le_500_599_path
    have h6 := sieveChunk_card_le_600_699_path
    have h7 := sieveChunk_card_le_700_799_path
    have h8 := sieveChunk_card_le_800_855_path
    simp [sieveChunks855, sieveChunksOfBounds, sieveBounds855, finsetCardSum]
    omega


/--
[factorialSieveCandidates_card_le_855](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.factorialSieveCandidates_card_le_855 := @_root_.factorialSieveCandidates_card_le_855_path


/--
[primeCounting_le_855](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma primeCounting_le_855_path : Nat.primeCounting 855 ≤ 147 :=
  (primeCounting_le_small_sieve_path 855).trans <| by
    have hsmall : smallSievePrimes.card = 10 := by decide
    have hcard := factorialSieveCandidates_card_le_855_path
    omega


/--
[primeCounting_le_855](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.primeCounting_le_855 := @_root_.primeCounting_le_855_path


/--
[factorialSieveCandidates_subset_sieveChunks917](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma factorialSieveCandidates_subset_sieveChunks917_path :
  factorialSieveCandidates 917 ⊆ finsetUnionList sieveChunks917 := by
  exact factorialSieveCandidates_subset_sieveChunksOfBounds_path (bounds := sieveBounds917) <| by
    intro m hm
    simp [sieveBounds917]
    omega


/--
[factorialSieveCandidates_subset_sieveChunks917](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.factorialSieveCandidates_subset_sieveChunks917 := @_root_.factorialSieveCandidates_subset_sieveChunks917_path


/--
[factorialSieveCandidates_card_le_917](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma factorialSieveCandidates_card_le_917_path :
  (factorialSieveCandidates 917).card ≤ 146 :=
  factorialSieveCandidates_card_le_of_chunks_path factorialSieveCandidates_subset_sieveChunks917_path <| by
    have h0 := sieveChunk_card_le_0_99_path
    have h1 := sieveChunk_card_le_100_199_path
    have h2 := sieveChunk_card_le_200_299_path
    have h3 := sieveChunk_card_le_300_399_path
    have h4 := sieveChunk_card_le_400_499_path
    have h5 := sieveChunk_card_le_500_599_path
    have h6 := sieveChunk_card_le_600_699_path
    have h7 := sieveChunk_card_le_700_799_path
    have h8 := sieveChunk_card_le_800_899_path
    have h9 := sieveChunk_card_le_900_917_path
    simp [sieveChunks917, sieveChunksOfBounds, sieveBounds917, finsetCardSum]
    omega


/--
[factorialSieveCandidates_card_le_917](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.factorialSieveCandidates_card_le_917 := @_root_.factorialSieveCandidates_card_le_917_path


/--
[primeCounting_le_917](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma primeCounting_le_917_path : Nat.primeCounting 917 ≤ 156 :=
  (primeCounting_le_small_sieve_path 917).trans <| by
    have hsmall : smallSievePrimes.card = 10 := by decide
    have hcard := factorialSieveCandidates_card_le_917_path
    omega


/--
[primeCounting_le_917](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.primeCounting_le_917 := @_root_.primeCounting_le_917_path


/--
[factorialSieveCandidates_subset_sieveChunks940](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma factorialSieveCandidates_subset_sieveChunks940_path :
  factorialSieveCandidates 940 ⊆ finsetUnionList sieveChunks940 := by
  exact factorialSieveCandidates_subset_sieveChunksOfBounds_path (bounds := sieveBounds940) <| by
    intro m hm
    simp [sieveBounds940]
    omega


/--
[factorialSieveCandidates_subset_sieveChunks940](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.factorialSieveCandidates_subset_sieveChunks940 := @_root_.factorialSieveCandidates_subset_sieveChunks940_path


/--
[factorialSieveCandidates_card_le_940](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma factorialSieveCandidates_card_le_940_path :
  (factorialSieveCandidates 940).card ≤ 149 :=
  factorialSieveCandidates_card_le_of_chunks_path factorialSieveCandidates_subset_sieveChunks940_path <| by
    have h0 := sieveChunk_card_le_0_99_path
    have h1 := sieveChunk_card_le_100_199_path
    have h2 := sieveChunk_card_le_200_299_path
    have h3 := sieveChunk_card_le_300_399_path
    have h4 := sieveChunk_card_le_400_499_path
    have h5 := sieveChunk_card_le_500_599_path
    have h6 := sieveChunk_card_le_600_699_path
    have h7 := sieveChunk_card_le_700_799_path
    have h8 := sieveChunk_card_le_800_899_path
    have h9 := sieveChunk_card_le_900_940_path
    simp [sieveChunks940, sieveChunksOfBounds, sieveBounds940, finsetCardSum]
    omega


/--
[factorialSieveCandidates_card_le_940](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.factorialSieveCandidates_card_le_940 := @_root_.factorialSieveCandidates_card_le_940_path


/--
[primeCounting_le_940](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma primeCounting_le_940_path : Nat.primeCounting 940 ≤ 159 :=
  (primeCounting_le_small_sieve_path 940).trans <| by
    have hsmall : smallSievePrimes.card = 10 := by decide
    have hcard := factorialSieveCandidates_card_le_940_path
    omega


/--
[primeCounting_le_940](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.primeCounting_le_940 := @_root_.primeCounting_le_940_path


/--
[factorialSieveCandidates_subset_sieveChunks944](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma factorialSieveCandidates_subset_sieveChunks944_path :
  factorialSieveCandidates 944 ⊆ finsetUnionList sieveChunks944 := by
  exact factorialSieveCandidates_subset_sieveChunksOfBounds_path (bounds := sieveBounds944) <| by
    intro m hm
    simp [sieveBounds944]
    omega


/--
[factorialSieveCandidates_subset_sieveChunks944](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.factorialSieveCandidates_subset_sieveChunks944 := @_root_.factorialSieveCandidates_subset_sieveChunks944_path


/--
[factorialSieveCandidates_card_le_944](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma factorialSieveCandidates_card_le_944_path :
  (factorialSieveCandidates 944).card ≤ 150 :=
  factorialSieveCandidates_card_le_of_chunks_path factorialSieveCandidates_subset_sieveChunks944_path <| by
    have h0 := sieveChunk_card_le_0_99_path
    have h1 := sieveChunk_card_le_100_199_path
    have h2 := sieveChunk_card_le_200_299_path
    have h3 := sieveChunk_card_le_300_399_path
    have h4 := sieveChunk_card_le_400_499_path
    have h5 := sieveChunk_card_le_500_599_path
    have h6 := sieveChunk_card_le_600_699_path
    have h7 := sieveChunk_card_le_700_799_path
    have h8 := sieveChunk_card_le_800_899_path
    have h9 := sieveChunk_card_le_900_944_path
    simp [sieveChunks944, sieveChunksOfBounds, sieveBounds944, finsetCardSum]
    omega


/--
[factorialSieveCandidates_card_le_944](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.factorialSieveCandidates_card_le_944 := @_root_.factorialSieveCandidates_card_le_944_path


/--
[primeCounting_le_944](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma primeCounting_le_944_path : Nat.primeCounting 944 ≤ 160 :=
  (primeCounting_le_small_sieve_path 944).trans <| by
    have hsmall : smallSievePrimes.card = 10 := by decide
    have hcard := factorialSieveCandidates_card_le_944_path
    omega


/--
[primeCounting_le_944](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.primeCounting_le_944 := @_root_.primeCounting_le_944_path


/--
[pow1291_1_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma pow1291_1_eq_path : 1291 ^ 1 = pow1291_1 := by
  norm_num [pow1291_1]


/--
[pow1291_1_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.pow1291_1_eq := @_root_.pow1291_1_eq_path


/--
[pow1291_2_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma pow1291_2_eq_path : 1291 ^ 2 = pow1291_2 := by
  norm_num [pow1291_2, pow1291_1]


/--
[pow1291_2_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.pow1291_2_eq := @_root_.pow1291_2_eq_path


/--
[pow1291_4_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma pow1291_4_eq_path : 1291 ^ 4 = pow1291_4 := by
  rw [show 4 = 2 * 2 by norm_num, pow_mul, pow1291_2_eq_path, pow_two, pow1291_4]


/--
[pow1291_4_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.pow1291_4_eq := @_root_.pow1291_4_eq_path


/--
[pow1291_8_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma pow1291_8_eq_path : 1291 ^ 8 = pow1291_8 := by
  rw [show 8 = 4 * 2 by norm_num, pow_mul, pow1291_4_eq_path, pow_two, pow1291_8]


/--
[pow1291_8_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.pow1291_8_eq := @_root_.pow1291_8_eq_path


/--
[pow1291_16_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma pow1291_16_eq_path : 1291 ^ 16 = pow1291_16 := by
  rw [show 16 = 8 * 2 by norm_num, pow_mul, pow1291_8_eq_path, pow_two, pow1291_16]


/--
[pow1291_16_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.pow1291_16_eq := @_root_.pow1291_16_eq_path


/--
[pow1291_32_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma pow1291_32_eq_path : 1291 ^ 32 = pow1291_32 := by
  rw [show 32 = 16 * 2 by norm_num, pow_mul, pow1291_16_eq_path, pow_two,
    pow1291_32]


/--
[pow1291_32_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.pow1291_32_eq := @_root_.pow1291_32_eq_path


/--
[pow1291_64_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma pow1291_64_eq_path : 1291 ^ 64 = pow1291_64 := by
  rw [show 64 = 32 * 2 by norm_num, pow_mul, pow1291_32_eq_path, pow_two,
    pow1291_64]


/--
[pow1291_64_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.pow1291_64_eq := @_root_.pow1291_64_eq_path


/--
[pow1291_128_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma pow1291_128_eq_path : 1291 ^ 128 = pow1291_128 := by
  rw [show 128 = 64 * 2 by norm_num, pow_mul, pow1291_64_eq_path, pow_two,
    pow1291_128]


/--
[pow1291_128_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.pow1291_128_eq := @_root_.pow1291_128_eq_path


/--
[pow1291_256_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma pow1291_256_eq_path : 1291 ^ 256 = pow1291_256 := by
  rw [show 256 = 128 * 2 by norm_num, pow_mul, pow1291_128_eq_path, pow_two,
    pow1291_256]


/--
[pow1291_256_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.pow1291_256_eq := @_root_.pow1291_256_eq_path


/--
[pow1291_512_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma pow1291_512_eq_path : 1291 ^ 512 = pow1291_512 := by
  rw [show 512 = 256 * 2 by norm_num, pow_mul, pow1291_256_eq_path, pow_two,
    pow1291_512]


/--
[pow1291_512_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.pow1291_512_eq := @_root_.pow1291_512_eq_path


/--
[pow1291_17_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma pow1291_17_eq_path : 1291 ^ 17 = pow1291_16 * pow1291_1 := by
  rw [show 17 = 16 + 1 by norm_num]
  rw [pow_add]
  rw [pow1291_16_eq_path, pow1291_1_eq_path]


/--
[pow1291_17_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.pow1291_17_eq := @_root_.pow1291_17_eq_path


/--
[pow1291_39_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma pow1291_39_eq_path :
  1291 ^ 39 = pow1291_32 * pow1291_4 * pow1291_2 * pow1291_1 := by
  rw [show 39 = 32 + 4 + 2 + 1 by norm_num]
  rw [pow_add, pow_add, pow_add]
  rw [pow1291_32_eq_path, pow1291_4_eq_path, pow1291_2_eq_path, pow1291_1_eq_path]


/--
[pow1291_39_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.pow1291_39_eq := @_root_.pow1291_39_eq_path


/--
[pow1291_95_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma pow1291_95_eq_path :
  1291 ^ 95 = pow1291_64 * pow1291_16 * pow1291_8 * pow1291_4 *
    pow1291_2 * pow1291_1 := by
  rw [show 95 = 64 + 16 + 8 + 4 + 2 + 1 by norm_num]
  rw [pow_add, pow_add, pow_add, pow_add, pow_add]
  rw [pow1291_64_eq_path, pow1291_16_eq_path, pow1291_8_eq_path, pow1291_4_eq_path,
    pow1291_2_eq_path, pow1291_1_eq_path]


/--
[pow1291_95_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.pow1291_95_eq := @_root_.pow1291_95_eq_path


/--
[pow1291_213_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma pow1291_213_eq_path :
  1291 ^ 213 = pow1291_128 * pow1291_64 * pow1291_16 * pow1291_4 *
    pow1291_1 := by
  rw [show 213 = 128 + 64 + 16 + 4 + 1 by norm_num]
  rw [pow_add, pow_add, pow_add, pow_add]
  rw [pow1291_128_eq_path, pow1291_64_eq_path, pow1291_16_eq_path, pow1291_4_eq_path,
    pow1291_1_eq_path]


/--
[pow1291_213_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.pow1291_213_eq := @_root_.pow1291_213_eq_path


/--
[pow1291_383_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma pow1291_383_eq_path :
  1291 ^ 383 = pow1291_256 * pow1291_64 * pow1291_32 * pow1291_16 *
    pow1291_8 * pow1291_4 * pow1291_2 * pow1291_1 := by
  rw [show 383 = 256 + 64 + 32 + 16 + 8 + 4 + 2 + 1 by norm_num]
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  rw [pow1291_256_eq_path, pow1291_64_eq_path, pow1291_32_eq_path, pow1291_16_eq_path,
    pow1291_8_eq_path, pow1291_4_eq_path, pow1291_2_eq_path, pow1291_1_eq_path]


/--
[pow1291_383_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.pow1291_383_eq := @_root_.pow1291_383_eq_path


/--
[pow1291_569_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma pow1291_569_eq_path :
  1291 ^ 569 = pow1291_512 * pow1291_32 * pow1291_16 * pow1291_8 *
    pow1291_1 := by
  rw [show 569 = 512 + 32 + 16 + 8 + 1 by norm_num]
  rw [pow_add, pow_add, pow_add, pow_add]
  rw [pow1291_512_eq_path, pow1291_32_eq_path, pow1291_16_eq_path, pow1291_8_eq_path,
    pow1291_1_eq_path]


/--
[pow1291_569_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.pow1291_569_eq := @_root_.pow1291_569_eq_path


/--
[pow1291_700_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma pow1291_700_eq_path :
  1291 ^ 700 = pow1291_512 * pow1291_128 * pow1291_32 * pow1291_16 *
    pow1291_8 * pow1291_4 := by
  rw [show 700 = 512 + 128 + 32 + 16 + 8 + 4 by norm_num]
  rw [pow_add, pow_add, pow_add, pow_add, pow_add]
  rw [pow1291_512_eq_path, pow1291_128_eq_path, pow1291_32_eq_path, pow1291_16_eq_path,
    pow1291_8_eq_path, pow1291_4_eq_path]


/--
[pow1291_700_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.pow1291_700_eq := @_root_.pow1291_700_eq_path


/--
[pow1291_759_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma pow1291_759_eq_path :
  1291 ^ 759 = pow1291_512 * pow1291_128 * pow1291_64 * pow1291_32 *
    pow1291_16 * pow1291_4 * pow1291_2 * pow1291_1 := by
  rw [show 759 = 512 + 128 + 64 + 32 + 16 + 4 + 2 + 1 by norm_num]
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  rw [pow1291_512_eq_path, pow1291_128_eq_path, pow1291_64_eq_path, pow1291_32_eq_path,
    pow1291_16_eq_path, pow1291_4_eq_path, pow1291_2_eq_path, pow1291_1_eq_path]


/--
[pow1291_759_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.pow1291_759_eq := @_root_.pow1291_759_eq_path


/--
[pow1291_781_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma pow1291_781_eq_path :
  1291 ^ 781 = pow1291_512 * pow1291_256 * pow1291_8 * pow1291_4 *
    pow1291_1 := by
  rw [show 781 = 512 + 256 + 8 + 4 + 1 by norm_num]
  rw [pow_add, pow_add, pow_add, pow_add]
  rw [pow1291_512_eq_path, pow1291_256_eq_path, pow1291_8_eq_path, pow1291_4_eq_path,
    pow1291_1_eq_path]


/--
[pow1291_781_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.pow1291_781_eq := @_root_.pow1291_781_eq_path


/--
[second_residual_mid_base_38](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma second_residual_mid_base_38_path :
  Nat.factorial 38 * 26 ^ 21 < 15 ^ 21 * 1291 ^ (38 - 21) := by
  rw [show 38 - 21 = 17 by norm_num, pow1291_17_eq_path]
  norm_num [Nat.factorial_eq_factorialBinarySplitting, Nat.factorialBinarySplitting,
    pow1291_512, pow1291_256, pow1291_128, pow1291_64, pow1291_32, pow1291_16,
    pow1291_8, pow1291_4, pow1291_2, pow1291_1]


/--
[second_residual_mid_base_38](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.second_residual_mid_base_38 := @_root_.second_residual_mid_base_38_path


/--
[second_residual_mid_base_76](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma second_residual_mid_base_76_path :
  Nat.factorial 76 * 26 ^ 37 < 15 ^ 37 * 1291 ^ (76 - 37) := by
  rw [show 76 - 37 = 39 by norm_num, pow1291_39_eq_path]
  norm_num [Nat.factorial_eq_factorialBinarySplitting, Nat.factorialBinarySplitting,
    pow1291_512, pow1291_256, pow1291_128, pow1291_64, pow1291_32, pow1291_16,
    pow1291_8, pow1291_4, pow1291_2, pow1291_1]


/--
[second_residual_mid_base_76](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.second_residual_mid_base_76 := @_root_.second_residual_mid_base_76_path


/--
[second_residual_mid_base_158](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma second_residual_mid_base_158_path :
  Nat.factorial 158 * 26 ^ 63 < 15 ^ 63 * 1291 ^ (158 - 63) := by
  rw [show 158 - 63 = 95 by norm_num, pow1291_95_eq_path]
  norm_num [Nat.factorial_eq_factorialBinarySplitting, Nat.factorialBinarySplitting,
    pow1291_512, pow1291_256, pow1291_128, pow1291_64, pow1291_32, pow1291_16,
    pow1291_8, pow1291_4, pow1291_2, pow1291_1]


/--
[second_residual_mid_base_158](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.second_residual_mid_base_158 := @_root_.second_residual_mid_base_158_path


/--
[second_residual_mid_base_310](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma second_residual_mid_base_310_path :
  Nat.factorial 310 * 26 ^ 97 < 15 ^ 97 * 1291 ^ (310 - 97) := by
  rw [show 310 - 97 = 213 by norm_num, pow1291_213_eq_path]
  norm_num [Nat.factorial_eq_factorialBinarySplitting, Nat.factorialBinarySplitting,
    pow1291_512, pow1291_256, pow1291_128, pow1291_64, pow1291_32, pow1291_16,
    pow1291_8, pow1291_4, pow1291_2, pow1291_1]


/--
[second_residual_mid_base_310](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.second_residual_mid_base_310 := @_root_.second_residual_mid_base_310_path


/--
[second_residual_mid_base_510](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma second_residual_mid_base_510_path :
  Nat.factorial 510 * 26 ^ 127 < 15 ^ 127 * 1291 ^ (510 - 127) := by
  rw [show 510 - 127 = 383 by norm_num, pow1291_383_eq_path]
  norm_num [Nat.factorial_eq_factorialBinarySplitting, Nat.factorialBinarySplitting,
    pow1291_512, pow1291_256, pow1291_128, pow1291_64, pow1291_32, pow1291_16,
    pow1291_8, pow1291_4, pow1291_2, pow1291_1]


/--
[second_residual_mid_base_510](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.second_residual_mid_base_510 := @_root_.second_residual_mid_base_510_path


/--
[second_residual_mid_base_716](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma second_residual_mid_base_716_path :
  Nat.factorial 716 * 26 ^ 147 < 15 ^ 147 * 1291 ^ (716 - 147) := by
  rw [show 716 - 147 = 569 by norm_num, pow1291_569_eq_path]
  norm_num [Nat.factorial_eq_factorialBinarySplitting, Nat.factorialBinarySplitting,
    pow1291_512, pow1291_256, pow1291_128, pow1291_64, pow1291_32, pow1291_16,
    pow1291_8, pow1291_4, pow1291_2, pow1291_1]


/--
[second_residual_mid_base_716](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.second_residual_mid_base_716 := @_root_.second_residual_mid_base_716_path


/--
[second_residual_mid_base_856](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma second_residual_mid_base_856_path :
  Nat.factorial 856 * 26 ^ 156 < 15 ^ 156 * 1291 ^ (856 - 156) := by
  rw [show 856 - 156 = 700 by norm_num, pow1291_700_eq_path]
  norm_num [Nat.factorial_eq_factorialBinarySplitting, Nat.factorialBinarySplitting,
    pow1291_512, pow1291_256, pow1291_128, pow1291_64, pow1291_32, pow1291_16,
    pow1291_8, pow1291_4, pow1291_2, pow1291_1]


/--
[second_residual_mid_base_856](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.second_residual_mid_base_856 := @_root_.second_residual_mid_base_856_path


/--
[second_residual_mid_base_918](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma second_residual_mid_base_918_path :
  Nat.factorial 918 * 26 ^ 159 < 15 ^ 159 * 1291 ^ (918 - 159) := by
  rw [show 918 - 159 = 759 by norm_num, pow1291_759_eq_path]
  norm_num [Nat.factorial_eq_factorialBinarySplitting, Nat.factorialBinarySplitting,
    pow1291_512, pow1291_256, pow1291_128, pow1291_64, pow1291_32, pow1291_16,
    pow1291_8, pow1291_4, pow1291_2, pow1291_1]


/--
[second_residual_mid_base_918](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.second_residual_mid_base_918 := @_root_.second_residual_mid_base_918_path


/--
[second_residual_mid_base_941](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma second_residual_mid_base_941_path :
  Nat.factorial 941 * 26 ^ 160 < 15 ^ 160 * 1291 ^ (941 - 160) := by
  rw [show 941 - 160 = 781 by norm_num, pow1291_781_eq_path]
  norm_num [Nat.factorial_eq_factorialBinarySplitting, Nat.factorialBinarySplitting,
    pow1291_512, pow1291_256, pow1291_128, pow1291_64, pow1291_32, pow1291_16,
    pow1291_8, pow1291_4, pow1291_2, pow1291_1]


/--
[second_residual_mid_base_941](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.second_residual_mid_base_941 := @_root_.second_residual_mid_base_941_path


/--
[mul_top_pow_lt_start_pow_of_scaled_top_le_start](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma mul_top_pow_lt_start_pow_of_scaled_top_le_start_path
  {F N k e n a b : ℕ} (he : e ≤ n) (hkpos : 0 < k)
  (htop : b * N ≤ a * k)
  (hconst : F * a ^ e < b ^ e * k ^ (n - e)) :
  F * N ^ e < k ^ n := by
  have htop_pow : b ^ e * N ^ e ≤ a ^ e * k ^ e := by
    simpa [Nat.mul_pow] using Nat.pow_le_pow_left htop e
  have hscaled_le : b ^ e * (F * N ^ e) ≤ F * (a ^ e * k ^ e) := by
    calc
      b ^ e * (F * N ^ e) = F * (b ^ e * N ^ e) := by ring
      _ ≤ F * (a ^ e * k ^ e) := Nat.mul_le_mul_left F htop_pow
  have hscaled_lt : F * (a ^ e * k ^ e) < b ^ e * k ^ n := by
    calc
      F * (a ^ e * k ^ e) = (F * a ^ e) * k ^ e := by ring
      _ < (b ^ e * k ^ (n - e)) * k ^ e :=
        Nat.mul_lt_mul_of_pos_right hconst (pow_pos hkpos e)
      _ = b ^ e * (k ^ (n - e) * k ^ e) := by ring
      _ = b ^ e * k ^ ((n - e) + e) := by rw [pow_add]
      _ = b ^ e * k ^ n := by rw [Nat.sub_add_cancel he]
  exact Nat.lt_of_mul_lt_mul_left (hscaled_le.trans_lt hscaled_lt)


/--
[mul_top_pow_lt_start_pow_of_scaled_top_le_start](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.mul_top_pow_lt_start_pow_of_scaled_top_le_start := @_root_.mul_top_pow_lt_start_pow_of_scaled_top_le_start_path


/--
[primeCounting_le_self](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma primeCounting_le_self_path (n : ℕ) : Nat.primeCounting n ≤ n := by
  rw [Nat.primeCounting, Nat.primeCounting']
  refine (Nat.count_mono_left (n := n + 1) (p := Nat.Prime)
    (q := fun m : ℕ => m ≠ 0) ?_).trans_eq ?_
  · intro k _ hk
    exact hk.ne_zero
  rw [add_comm n 1, Nat.count_add]
  simp [Nat.count_succ]


/--
[primeCounting_le_self](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.primeCounting_le_self := @_root_.primeCounting_le_self_path


/--
[factorial_scaled_bound_step](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma factorial_scaled_bound_step_path {m P : ℕ} (hP : P ≤ m) (hm : m + 1 < 1291)
  (h : Nat.factorial m * 26 ^ P < 15 ^ P * 1291 ^ (m - P)) :
  Nat.factorial (m + 1) * 26 ^ P < 15 ^ P * 1291 ^ (m + 1 - P) := by
  have hmul :
    (m + 1) * (Nat.factorial m * 26 ^ P) <
      1291 * (15 ^ P * 1291 ^ (m - P)) :=
    Nat.mul_lt_mul_of_lt_of_le hm h.le (by positivity)
  calc
    Nat.factorial (m + 1) * 26 ^ P = (m + 1) * (Nat.factorial m * 26 ^ P) := by
      rw [Nat.factorial_succ]
      ring
    _ < 1291 * (15 ^ P * 1291 ^ (m - P)) := hmul
    _ = 15 ^ P * 1291 ^ (m + 1 - P) := by
      have hsub : m + 1 - P = (m - P) + 1 := by omega
      rw [hsub, pow_add]
      ring


/--
[factorial_scaled_bound_step](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.factorial_scaled_bound_step := @_root_.factorial_scaled_bound_step_path


/--
[factorial_scaled_bound_of_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma factorial_scaled_bound_of_le_path {lo n P : ℕ} (hlo : lo ≤ n) (hn : n < 1291)
  (hP : P ≤ lo)
  (hbase : Nat.factorial lo * 26 ^ P < 15 ^ P * 1291 ^ (lo - P)) :
  Nat.factorial n * 26 ^ P < 15 ^ P * 1291 ^ (n - P) := by
  induction n, hlo using Nat.le_induction with
  | base => exact hbase
  | succ m hm ih =>
    exact factorial_scaled_bound_step_path (hP.trans hm) (by omega) (ih (by omega))


/--
[factorial_scaled_bound_of_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.factorial_scaled_bound_of_le := @_root_.factorial_scaled_bound_of_le_path


/--
[scaled_pow_le_of_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma scaled_pow_le_of_le_path {e P n k : ℕ} (heP : e ≤ P) (hPn : P ≤ n)
  (hk15 : 15 ≤ k) :
  15 ^ P * k ^ (n - P) ≤ 15 ^ e * k ^ (n - e) := by
  have hpow : 15 ^ (P - e) ≤ k ^ (P - e) := Nat.pow_le_pow_left hk15 _
  calc
    15 ^ P * k ^ (n - P) = 15 ^ e * (15 ^ (P - e) * k ^ (n - P)) := by
      nth_rewrite 1 [show P = e + (P - e) by omega]
      rw [pow_add]
      ring
    _ ≤ 15 ^ e * (k ^ (P - e) * k ^ (n - P)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
    _ = 15 ^ e * k ^ ((P - e) + (n - P)) := by rw [pow_add]
    _ = 15 ^ e * k ^ (n - e) := by
      congr 2
      omega


/--
[scaled_pow_le_of_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.scaled_pow_le_of_le := @_root_.scaled_pow_le_of_le_path


/--
[factorial_mul_scaled_primeCounting_lt_of_segment](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma factorial_mul_scaled_primeCounting_lt_of_segment_path {lo n P k : ℕ}
  (hlo : lo ≤ n) (hn : n < 1291) (hPlo : P ≤ lo) (hpi : Nat.primeCounting n ≤ P)
  (hbase : Nat.factorial lo * 26 ^ P < 15 ^ P * 1291 ^ (lo - P))
  (hk : 1291 ≤ k) :
  Nat.factorial n * 26 ^ Nat.primeCounting n <
    15 ^ Nat.primeCounting n * k ^ (n - Nat.primeCounting n) := by
  have hfixed1291 := factorial_scaled_bound_of_le_path hlo hn hPlo hbase
  have hfixedk :
    Nat.factorial n * 26 ^ P < 15 ^ P * k ^ (n - P) :=
    hfixed1291.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _))
  have hlhs :
    Nat.factorial n * 26 ^ Nat.primeCounting n ≤ Nat.factorial n * 26 ^ P :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num : 0 < 26) hpi)
  have hrhs :
    15 ^ P * k ^ (n - P) ≤
      15 ^ Nat.primeCounting n * k ^ (n - Nat.primeCounting n) :=
    scaled_pow_le_of_le_path hpi (hPlo.trans hlo) (by omega)
  exact hlhs.trans_lt (hfixedk.trans_le hrhs)


/--
[factorial_mul_scaled_primeCounting_lt_of_segment](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.factorial_mul_scaled_primeCounting_lt_of_segment := @_root_.factorial_mul_scaled_primeCounting_lt_of_segment_path


/--
[second_residual_mid_primeCounting_lt_start_pow](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLargeCertificates.lean)
-/
@[path]
private lemma second_residual_mid_primeCounting_lt_start_pow_path
  {n k : ℕ}
-- given
  (hn38 : 38 ≤ n)
  (hnlt945 : n < 945)
  (hk1291 : 1291 ≤ k) :
-- imply
  Nat.factorial n * (k + n - 1) ^ Nat.primeCounting n < k ^ n := by
-- proof
  have hkpos : 0 < k := by omega
  have htop : 15 * (k + n - 1) ≤ 26 * k := by omega
  apply mul_top_pow_lt_start_pow_of_scaled_top_le_start_path (a := 26) (b := 15)
  · exact primeCounting_le_self_path _
  · exact hkpos
  · exact htop
  · by_cases hn75 : n ≤ 75
    · have hpi := (Nat.monotone_primeCounting hn75).trans primeCounting_le_75_path
      exact factorial_mul_scaled_primeCounting_lt_of_segment_path hn38 (by omega) (by norm_num)
        hpi second_residual_mid_base_38_path hk1291
    by_cases hn157 : n ≤ 157
    · have hpi := (Nat.monotone_primeCounting hn157).trans primeCounting_le_157_path
      exact factorial_mul_scaled_primeCounting_lt_of_segment_path (by omega : 76 ≤ n)
        (by omega) (by norm_num) hpi second_residual_mid_base_76_path hk1291
    by_cases hn309 : n ≤ 309
    · have hpi := (Nat.monotone_primeCounting hn309).trans primeCounting_le_309_path
      exact factorial_mul_scaled_primeCounting_lt_of_segment_path (by omega : 158 ≤ n)
        (by omega) (by norm_num) hpi second_residual_mid_base_158_path hk1291
    by_cases hn509 : n ≤ 509
    · have hpi := (Nat.monotone_primeCounting hn509).trans primeCounting_le_509_path
      exact factorial_mul_scaled_primeCounting_lt_of_segment_path (by omega : 310 ≤ n)
        (by omega) (by norm_num) hpi second_residual_mid_base_310_path hk1291
    by_cases hn715 : n ≤ 715
    · have hpi := (Nat.monotone_primeCounting hn715).trans primeCounting_le_715_path
      exact factorial_mul_scaled_primeCounting_lt_of_segment_path (by omega : 510 ≤ n)
        (by omega) (by norm_num) hpi second_residual_mid_base_510_path hk1291
    by_cases hn855 : n ≤ 855
    · have hpi := (Nat.monotone_primeCounting hn855).trans primeCounting_le_855_path
      exact factorial_mul_scaled_primeCounting_lt_of_segment_path (by omega : 716 ≤ n)
        (by omega) (by norm_num) hpi second_residual_mid_base_716_path hk1291
    by_cases hn917 : n ≤ 917
    · have hpi := (Nat.monotone_primeCounting hn917).trans primeCounting_le_917_path
      exact factorial_mul_scaled_primeCounting_lt_of_segment_path (by omega : 856 ≤ n)
        (by omega) (by norm_num) hpi second_residual_mid_base_856_path hk1291
    by_cases hn940 : n ≤ 940
    · have hpi := (Nat.monotone_primeCounting hn940).trans primeCounting_le_940_path
      exact factorial_mul_scaled_primeCounting_lt_of_segment_path (by omega : 918 ≤ n)
        (by omega) (by norm_num) hpi second_residual_mid_base_918_path hk1291
    have hn944 : n ≤ 944 := by omega
    have hpi := (Nat.monotone_primeCounting hn944).trans primeCounting_le_944_path
    exact factorial_mul_scaled_primeCounting_lt_of_segment_path (by omega : 941 ≤ n)
      (by omega) (by norm_num) hpi second_residual_mid_base_941_path hk1291


-- created on 2026-10-23
-- updated on 2026-12-30