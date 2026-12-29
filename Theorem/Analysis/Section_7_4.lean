module
public import Mathlib
public import Theorem.Analysis.Section_7_3


public section

/-!
# Analysis I, Section 7.4: Rearrangement of series

I have attempted to make the translation as faithful a paraphrasing as possible of the original text.  When there is a choice between a more idiomatic Lean solution and a more faithful translation, I have generally chosen the latter.  In particular, there will be places where the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided doing so.

Main constructions and results of this section:

- Rearrangement of non-negative or absolutely convergent series.
-/
namespace Chapter7

theorem Series.sum_eq_sum (b:ℕ → ℝ) {N:ℤ} (hN: N ≥ 0) : ∑ n ∈ .Icc 0 N, (if 0 ≤ n then b n.toNat else 0) = ∑ n ∈ .Iic N.toNat, b n := by
      convert Finset.sum_image (g := Int.ofNat) (by simp)
      · ext x; simp; constructor
        . intro ⟨ _, _ ⟩; use x.toNat; omega
        grind
      · simp [Int.natCast_nonneg, Int.toNat_natCast]

/-- Proposition 7.4.1 -/
theorem Series.converges_of_permute_nonneg {a:ℕ → ℝ} (ha: (a:Series).nonneg) (hconv: (a:Series).converges)
  {f: ℕ → ℕ} (hf: Function.Bijective f) :
    (fun n ↦ a (f n) : Series).converges ∧ (a:Series).sum = (fun n ↦ a (f n) : Series).sum := by
  -- This proof is written to follow the structure of the original text.
  set af : ℕ → ℝ := fun n ↦ a (f n)
  have haf : (af:Series).nonneg := by
    intro n; by_cases h : n ≥ 0 <;> simp [h, af]
    specialize ha (f n.toNat); grind
  set S := (a:Series).partial
  set T := (af:Series).partial
  have hSmono : Monotone S := Series.partial_of_nonneg ha
  have hTmono : Monotone T := Series.partial_of_nonneg haf
  set L := iSup S
  set L' := iSup T
  have hSBound : ∃ Q, ∀ N, S N ≤ Q := (converges_of_nonneg_iff ha).mp hconv
  suffices : (∃ Q, ∀ M, T M ≤ Q) ∧ L = L'
  . have Ssum : L = (a:Series).sum := by
      symm; apply sum_of_converges; simp [convergesTo, L]
      apply tendsto_atTop_isLUB hSmono (isLUB_csSup _ _)
      . use (S 0); aesop
      choose Q hQ using hSBound; use Q; simp [upperBounds, hQ]
    have Tsum : L' = (af:Series).sum := by
      symm; apply sum_of_converges; simp [convergesTo, L']
      apply tendsto_atTop_isLUB hTmono (isLUB_csSup _ _)
      . use (T 0); aesop
      choose Q hQ using this.1; use Q; simp [upperBounds, hQ]
    simp [←Ssum, ←Tsum, this.2, converges_of_nonneg_iff haf]
    convert this.1
  have hTL (M:ℤ) : T M ≤ L := by
    by_cases hM : M ≥ 0
    swap
    . have hM' : M < 0 := by linarith
      have hbd : BddAbove (Set.range S) := by
        obtain ⟨Q, hQ⟩ := hSBound
        exact ⟨Q, by rintro _ ⟨n, rfl⟩; exact hQ n⟩
      have hSneg : S (-1) = 0 := by
        simpa [S] using Series.partial_of_lt (s := (a : Series)) (N := -1) (by simp : (-1 : ℤ) < (a : Series).m)
      simpa [T, Series.partial, hM', hSneg] using le_ciSup hbd (-1)
    set Y := Finset.Iic M.toNat
    have hN : ∃ N, ∀ m ∈ Y, f m ≤ N := by
      use (Y.image f).sup id; intro m hm
      apply Finset.le_sup (f := id); grind
    choose N hN using hN
    calc
      _ = ∑ m ∈ Y, af m := by simp [T, Series.partial, af]; exact sum_eq_sum af hM
      _ = ∑ n ∈ f '' Y, a n := by symm; convert Finset.sum_image (by solve_by_elim [hf.injective]); simp
      _ ≤ ∑ n ∈ .Iic N, a n := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro _ _; aesop
        intro i _ _; specialize ha i; aesop
      _ = S N := by simp [S, Series.partial]; symm; apply sum_eq_sum (N:=N) a; positivity
      _ ≤ L := by apply le_ciSup _ (N:ℤ); simp [BddAbove, Set.Nonempty, upperBounds, hSBound]
  have hTbound : ∃ Q, ∀ M, T M ≤ Q := by use L
  simp [hTbound]
  have hSL' (N:ℤ) : S N ≤ L' := by
    by_cases hN : N ≥ 0
    swap
    . have hN' : N < 0 := by linarith
      have hbd : BddAbove (Set.range T) := by
        obtain ⟨Q, hQ⟩ := hTbound
        exact ⟨Q, by rintro _ ⟨n, rfl⟩; exact hQ n⟩
      have hTneg : T (-1) = 0 := by
        simpa [T] using Series.partial_of_lt (s := (af : Series)) (N := -1) (by simp : (-1 : ℤ) < (af : Series).m)
      simpa [S, Series.partial, hN', hTneg] using le_ciSup hbd (-1)
    set X := Finset.Iic N.toNat
    have hM : ∃ M, ∀ n ∈ X, ∃ m, f m = n ∧ m ≤ M := by
      use (X.preimage f (Set.injOn_of_injective hf.1)).sup id
      intro n hn; choose m hm using hf.2 n
      refine ⟨ _, hm, ?_ ⟩
      apply Finset.le_sup (f := id)
      simp [Finset.mem_preimage, hm, hn]
    choose M hM using hM
    have sum_eq_sum (b:ℕ → ℝ) {N:ℤ} (hN: N ≥ 0)
      : ∑ n ∈ .Icc 0 N, (if 0 ≤ n then b n.toNat else 0) = ∑ n ∈ .Iic N.toNat, b n := by
      convert Finset.sum_image (g := Int.ofNat) (by simp)
      · ext x; simp; constructor
        . intro ⟨ _, _ ⟩; use x.toNat; omega
        grind
      · simp [Int.natCast_nonneg, Int.toNat_natCast]
    calc
      _ = ∑ n ∈ X, a n := by simp [S, sum_eq_sum, hN, X]
      _ = ∑ n ∈ ((Finset.Iic M).filter (f · ∈ X)).image f, a n := by
        congr; ext; simp; constructor
        . intro h; obtain ⟨ m, rfl, hm' ⟩ := hM _ h; use m
        rintro ⟨ _, ⟨ _, _⟩, rfl ⟩; simp_all
      _ ≤ ∑ m ∈ .Iic M, af m := by
        rw [Finset.sum_image (by solve_by_elim [hf.injective])]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        . aesop
        intro i _ _; specialize haf i; aesop
      _ = T M := by simp [T, Series.partial, af]; symm; apply sum_eq_sum af; positivity
      _ ≤ L' := by apply le_ciSup _ (M:ℤ); simp [BddAbove, Set.Nonempty, upperBounds, hTbound]
  linarith [ciSup_le hSL', ciSup_le hTL]

open Filter in
private theorem Series.nat_convergesTo_iff (a : ℕ → ℝ) (L : ℝ) :
    (a : Series).convergesTo L ↔
      Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop (nhds L) := by
  unfold convergesTo
  rw [← Nat.map_cast_int_atTop, tendsto_map'_iff]
  have h (n : ℕ) : (a : Series).partial n = ∑ i ∈ Finset.range (n + 1), a i := by
    simpa [Series.partial, Nat.range_succ_eq_Iic] using Series.sum_eq_sum a (Nat.cast_nonneg n)
  simp only [Function.comp_def, h]
  exact tendsto_add_atTop_iff_nat (f := fun n => ∑ i ∈ Finset.range n, a i) 1

set_option maxHeartbeats 600000 in
theorem Series.absConverges_of_permute {a : ℕ → ℝ} (ha : (a : Series).absConverges)
    {f : ℕ → ℕ} (hf : Function.Bijective f) :
    (fun n ↦ a (f n) : Series).absConverges ∧
      (a : Series).sum = (fun n ↦ a (f n) : Series).sum := by
  have habs (b : ℕ → ℝ) : (b : Series).absConverges ↔ Summable (fun n => |b n|) := by
    have heq : (b : Series).abs = (fun n => |b n| : Series) := by
      ext n <;> simp [Series.abs, Series.mk'] <;> split <;> simp_all
    rw [absConverges, heq]
    exact exists_congr fun L => (nat_convergesTo_iff (fun n => |b n|) L).trans
      (hasSum_iff_tendsto_nat_of_nonneg (fun n => abs_nonneg (b n)) L).symm
  let e := Equiv.ofBijective f hf
  have hs := (habs a).mp ha
  refine ⟨(habs (fun n => a (f n))).mpr (e.summable_iff.mpr hs), ?_⟩
  have h : Summable a := summable_abs_iff.mp hs
  have h' : HasSum (fun n => a (f n)) (∑' n, a n) := e.hasSum_iff.mpr h.hasSum
  exact (sum_of_converges ((nat_convergesTo_iff a _).mpr h.hasSum.tendsto_sum_nat)).trans
    (sum_of_converges ((nat_convergesTo_iff (fun n => a (f n)) _).mpr h'.tendsto_sum_nat)).symm

end Chapter7
