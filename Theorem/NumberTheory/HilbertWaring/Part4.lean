module
import all Def.NumberTheory.HilbertWaring
import all Def.NumberTheory.HilbertWaring.Part2
import all Def.NumberTheory.HilbertWaring.Part3
import all Def.NumberTheory.HilbertWaring.Part4
import all Def.NumberTheory.HilbertWaring.Part5
import all Theorem.NumberTheory.HilbertWaring.Part3
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Def.Combinatorics.Schnirelmann
public import Lemma.Finset.Schnirelmann
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic
public import Def.NumberTheory.HilbertWaring.Part5


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/HilbertWaring.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/
/-!
# Hilbert–Waring theorem

This file proves the Hilbert–Waring theorem by Linnik's elementary method. It develops
divisor-counting estimates and an inductive mean-value bound for polynomial Weyl sums, then
combines them with Schnirelmann's sumset inequality to obtain a finite additive basis of power sums.
-/
namespace MathlibExt.NumberTheory.HilbertWaringWanted

open Finset

open scoped Pointwise

private theorem hw_card_pairs_max_eq_le (L t : ℕ) :
    #({p ∈ (Finset.Icc 1 L).product (Finset.Icc 1 L) | max p.1 p.2 = t}) ≤ 2 * t := by
  let U := ({t} : Finset ℕ).product (Finset.Icc 1 t)
  let V := (Finset.Icc 1 t).product ({t} : Finset ℕ)
  have hsub : {p ∈ (Finset.Icc 1 L).product (Finset.Icc 1 L) | max p.1 p.2 = t} ⊆
      U ∪ V := by
    rintro ⟨a, b⟩ hp
    rcases mem_filter.mp hp with ⟨hpbox, hmax⟩
    rcases mem_product.mp hpbox with ⟨ha, hb⟩
    have ha' := mem_Icc.mp ha
    have hb' := mem_Icc.mp hb
    rcases max_choice a b with h | h
    · have hat : a = t := h.symm.trans hmax
      apply mem_union.mpr
      left
      apply mem_product.mpr
      exact ⟨by simp [hat], mem_Icc.mpr ⟨hb'.1, by omega⟩⟩
    · have hbt : b = t := h.symm.trans hmax
      apply mem_union.mpr
      right
      apply mem_product.mpr
      exact ⟨mem_Icc.mpr ⟨ha'.1, by omega⟩, by simp [hbt]⟩
  calc
    #({p ∈ (Finset.Icc 1 L).product (Finset.Icc 1 L) | max p.1 p.2 = t}) ≤ #(U ∪ V) :=
      card_le_card hsub
    _ ≤ #U + #V := card_union_le _ _
    _ = 2 * t := by simp [U, V, Nat.card_Icc]; omega

private theorem hw_sum_inv_max_le (L : ℕ) :
    (∑ a ∈ Finset.Icc 1 L, ∑ b ∈ Finset.Icc 1 L,
      ((max a b : ℕ) : ℝ)⁻¹) ≤ 2 * L := by
  let P := (Finset.Icc 1 L).product (Finset.Icc 1 L)
  have hmap : ∀ p ∈ P, max p.1 p.2 ∈ Finset.Icc 1 L := by
    rintro ⟨a, b⟩ hp
    have hp' := mem_product.mp (show (a, b) ∈
      (Finset.Icc 1 L).product (Finset.Icc 1 L) by simpa [P] using hp)
    rw [mem_Icc]
    have ha := mem_Icc.mp hp'.1
    have hb := mem_Icc.mp hp'.2
    omega
  rw [show (∑ a ∈ Finset.Icc 1 L, ∑ b ∈ Finset.Icc 1 L,
      ((max a b : ℕ) : ℝ)⁻¹) =
      ∑ p ∈ P, ((max p.1 p.2 : ℕ) : ℝ)⁻¹ by simp [P, Finset.sum_product]]
  rw [← Finset.sum_fiberwise_of_maps_to hmap
    (fun p : ℕ × ℕ ↦ ((max p.1 p.2 : ℕ) : ℝ)⁻¹)]
  calc
    (∑ t ∈ Finset.Icc 1 L, ∑ p ∈ P with max p.1 p.2 = t,
        ((max p.1 p.2 : ℕ) : ℝ)⁻¹) =
        ∑ t ∈ Finset.Icc 1 L,
          (#({p ∈ P | max p.1 p.2 = t}) : ℝ) / t := by
      apply sum_congr rfl
      intro t ht
      rw [sum_congr rfl (fun p hp ↦ by rw [(mem_filter.mp hp).2])]
      simp [div_eq_mul_inv]
    _ ≤ ∑ _t ∈ Finset.Icc 1 L, (2 : ℝ) := by
      gcongr with t ht
      have ht0 : (0 : ℝ) < t := by exact_mod_cast (mem_Icc.mp ht).1
      rw [div_le_iff₀ ht0]
      exact_mod_cast hw_card_pairs_max_eq_le L t
    _ = 2 * L := by simp [Nat.card_Icc]; ring

private theorem hw_sum_common_divisor_inv_max_le (H d : ℕ) (hd : 0 < d) :
    (∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
      if d ∣ a ∧ d ∣ b then (d : ℝ) / max a b else 0) ≤
        2 * H * (d : ℝ)⁻¹ := by
  let P := (Finset.Icc 1 H).product (Finset.Icc 1 H)
  let S := P.filter fun p ↦ d ∣ p.1 ∧ d ∣ p.2
  let Q := (Finset.Icc 1 (H / d)).product (Finset.Icc 1 (H / d))
  let f : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 / d, p.2 / d)
  have hf_inj : Set.InjOn f {p | p ∈ S} := by
    intro p hp q hq hpq
    have hp' : d ∣ p.1 ∧ d ∣ p.2 := by simpa [S] using (mem_filter.mp hp).2
    have hq' : d ∣ q.1 ∧ d ∣ q.2 := by simpa [S] using (mem_filter.mp hq).2
    apply Prod.ext
    · simpa [f, Nat.mul_div_cancel' hp'.1, Nat.mul_div_cancel' hq'.1] using
        congrArg (fun z ↦ d * z.1) hpq
    · simpa [f, Nat.mul_div_cancel' hp'.2, Nat.mul_div_cancel' hq'.2] using
        congrArg (fun z ↦ d * z.2) hpq
  have hf_map : S.image f ⊆ Q := by
    intro q hq
    rcases mem_image.mp hq with ⟨p, hp, rfl⟩
    have hpP := (mem_filter.mp hp).1
    have hpD := (mem_filter.mp hp).2
    have hpbox := mem_product.mp hpP
    have hp1 := mem_Icc.mp hpbox.1
    have hp2 := mem_Icc.mp hpbox.2
    apply mem_product.mpr
    constructor <;> apply mem_Icc.mpr
    · exact ⟨Nat.div_pos (Nat.le_of_dvd hp1.1 hpD.1) hd,
        Nat.div_le_div_right hp1.2⟩
    · exact ⟨Nat.div_pos (Nat.le_of_dvd hp2.1 hpD.2) hd,
        Nat.div_le_div_right hp2.2⟩
  have hweight : ∀ p ∈ S,
      (d : ℝ) / max p.1 p.2 = ((max (f p).1 (f p).2 : ℕ) : ℝ)⁻¹ := by
    rintro ⟨a, b⟩ hp
    have hpD := (mem_filter.mp hp).2
    obtain ⟨u, rfl⟩ := hpD.1
    obtain ⟨v, rfl⟩ := hpD.2
    simp only [f]
    rw [Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]
    rw [max_mul_mul_left]
    push_cast
    field_simp
  rw [show (∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
      if d ∣ a ∧ d ∣ b then (d : ℝ) / max a b else 0) =
      ∑ p ∈ S, (d : ℝ) / max p.1 p.2 by
        rw [show S = P.filter (fun p ↦ d ∣ p.1 ∧ d ∣ p.2) from rfl, sum_filter]
        rw [show P = (Finset.Icc 1 H).product (Finset.Icc 1 H) from rfl]
        exact (Finset.sum_product (Finset.Icc 1 H) (Finset.Icc 1 H)
          (fun p ↦ if d ∣ p.1 ∧ d ∣ p.2 then (d : ℝ) / max p.1 p.2 else 0)).symm]
  calc
    (∑ p ∈ S, (d : ℝ) / max p.1 p.2) =
        ∑ q ∈ S.image f, ((max q.1 q.2 : ℕ) : ℝ)⁻¹ := by
      rw [Finset.sum_image hf_inj]
      exact sum_congr rfl hweight
    _ ≤ ∑ q ∈ Q, ((max q.1 q.2 : ℕ) : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hf_map (by
        intro q hq hnot
        exact inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ 2 * (H / d : ℕ) := by
      simpa [Q, Finset.sum_product] using hw_sum_inv_max_le (H / d)
    _ ≤ 2 * H * (d : ℝ)⁻¹ := by
      rw [mul_assoc, ← div_eq_mul_inv]
      gcongr
      exact Nat.cast_div_le

private theorem hw_sum_gcd_inv_max_le (H n : ℕ) (hn : n ≠ 0) :
    (∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
      if a.gcd b ∣ n then (a.gcd b : ℝ) / max a b else 0) ≤
        2 * H * hwSigmaInv n := by
  calc
    (∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
      if a.gcd b ∣ n then (a.gcd b : ℝ) / max a b else 0) ≤
        ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
          ∑ d ∈ n.divisors,
            if d ∣ a ∧ d ∣ b then (d : ℝ) / max a b else 0 := by
      gcongr with a ha b hb
      split_ifs with hg
      · have ha0 : 0 < a := (mem_Icc.mp ha).1
        have hg0 : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ ha0
        have hgmem : a.gcd b ∈ n.divisors := Nat.mem_divisors.mpr ⟨hg, hn⟩
        simpa [Nat.gcd_dvd_left, Nat.gcd_dvd_right] using
          (Finset.single_le_sum (s := n.divisors)
            (f := fun d ↦ if d ∣ a ∧ d ∣ b then (d : ℝ) / max a b else 0)
            (fun d hd ↦ by positivity) hgmem)
      · positivity
    _ = ∑ d ∈ n.divisors, ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
          if d ∣ a ∧ d ∣ b then (d : ℝ) / max a b else 0 := by
      simp_rw [Finset.sum_comm (s := Finset.Icc 1 H) (t := n.divisors)]
    _ ≤ ∑ d ∈ n.divisors, 2 * H * (d : ℝ)⁻¹ := by
      gcongr with d hd
      exact hw_sum_common_divisor_inv_max_le H d (Nat.pos_of_mem_divisors hd)
    _ = 2 * H * hwSigmaInv n := by
      simp [hwSigmaInv, Finset.mul_sum]

private theorem hw_summable_inv_sq : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  have h := Real.summable_one_div_nat_pow.mpr (show 1 < 2 by norm_num)
  simpa only [one_div] using h

private theorem hw_sum_inv_sq_le_zetaTwo (s : Finset ℕ) :
    (∑ n ∈ s, ((n : ℝ) ^ 2)⁻¹) ≤ hwZetaTwo := by
  exact hw_summable_inv_sq.sum_le_tsum s (by
    intro i hi
    exact inv_nonneg.mpr (sq_nonneg _))

private theorem hw_zetaTwo_nonneg : 0 ≤ hwZetaTwo := by
  exact tsum_nonneg fun _ ↦ by positivity

private theorem hw_sum_multiples_inv_sq_le (H g : ℕ) (hg : 0 < g) :
    (∑ d ∈ Finset.Icc 1 H with g ∣ d, ((d : ℝ) ^ 2)⁻¹) ≤
      ((g : ℝ) ^ 2)⁻¹ * hwZetaTwo := by
  let S := (Finset.Icc 1 H).filter fun d ↦ g ∣ d
  let Q := Finset.Icc 1 (H / g)
  let f : ℕ → ℕ := fun d ↦ d / g
  have hf_inj : Set.InjOn f {d | d ∈ S} := by
    intro d hd e he hde
    have hd' : d ∈ S := hd
    have he' : e ∈ S := he
    have hdd : g ∣ d := (mem_filter.mp hd').2
    have hed : g ∣ e := (mem_filter.mp he').2
    simpa [f, Nat.mul_div_cancel' hdd, Nat.mul_div_cancel' hed] using
      congrArg (fun z ↦ g * z) hde
  have hf_map : S.image f ⊆ Q := by
    intro q hq
    rcases mem_image.mp hq with ⟨d, hdS, rfl⟩
    have hdD := (mem_filter.mp hdS).2
    have hdI := mem_Icc.mp (mem_filter.mp hdS).1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hdI.1 hdD) hg,
      Nat.div_le_div_right hdI.2⟩
  have hweight : ∀ d ∈ S,
      ((d : ℝ) ^ 2)⁻¹ = ((g : ℝ) ^ 2)⁻¹ * (((f d : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro d hdS
    have hdD := (mem_filter.mp hdS).2
    obtain ⟨u, rfl⟩ := hdD
    rw [show f (g * u) = u by simp [f, Nat.mul_div_cancel_left _ hg]]
    push_cast
    simp [mul_pow, mul_comm]
  change (∑ d ∈ S, ((d : ℝ) ^ 2)⁻¹) ≤ ((g : ℝ) ^ 2)⁻¹ * hwZetaTwo
  calc
    (∑ d ∈ S, ((d : ℝ) ^ 2)⁻¹) =
        ∑ q ∈ S.image f, ((g : ℝ) ^ 2)⁻¹ * ((q : ℝ) ^ 2)⁻¹ := by
      rw [Finset.sum_image hf_inj]
      exact sum_congr rfl hweight
    _ ≤ ∑ q ∈ Q, ((g : ℝ) ^ 2)⁻¹ * ((q : ℝ) ^ 2)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hf_map (by
        intro q hq hnot
        positivity)
    _ = ((g : ℝ) ^ 2)⁻¹ * ∑ q ∈ Q, ((q : ℝ) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
    _ ≤ ((g : ℝ) ^ 2)⁻¹ * hwZetaTwo := by
      gcongr
      exact hw_sum_inv_sq_le_zetaTwo Q

private theorem hw_card_common_multiples (x d e : ℕ) :
    #({n ∈ Finset.Icc 1 x | d ∣ n ∧ e ∣ n}) = x / d.lcm e := by
  rw [← Nat.card_multiples' x (d.lcm e)]
  congr 1
  ext n
  simp only [Nat.lcm_dvd_iff, mem_filter, mem_Icc, mem_range, Nat.lt_succ_iff]
  omega

private theorem hw_sum_common_divisor_kernel (x g : ℕ) :
    (∑ d ∈ Finset.Icc 1 x, ∑ e ∈ Finset.Icc 1 x,
      if g ∣ d ∧ g ∣ e then
        (g : ℝ) * ((d : ℝ) ^ 2)⁻¹ * ((e : ℝ) ^ 2)⁻¹ else 0) =
      (g : ℝ) * (∑ d ∈ Finset.Icc 1 x with g ∣ d, ((d : ℝ) ^ 2)⁻¹) ^ 2 := by
  rw [pow_two, Finset.sum_mul_sum]
  rw [Finset.mul_sum]
  simp_rw [Finset.sum_filter]
  apply sum_congr rfl
  intro d hd
  by_cases hdg : g ∣ d
  · simp only [hdg, true_and, ite_true]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro e he
    by_cases heg : g ∣ e <;> simp [heg, mul_assoc]
  · simp [hdg]

private theorem hw_divisor_kernel_le (x : ℕ) :
    (∑ d ∈ Finset.Icc 1 x, ∑ e ∈ Finset.Icc 1 x,
      ((d : ℝ) * e * d.lcm e)⁻¹) ≤ hwZetaTwo ^ 3 := by
  let D := Finset.Icc 1 x
  calc
    (∑ d ∈ D, ∑ e ∈ D, ((d : ℝ) * e * d.lcm e)⁻¹) =
        ∑ d ∈ D, ∑ e ∈ D,
          (d.gcd e : ℝ) * ((d : ℝ) ^ 2)⁻¹ * ((e : ℝ) ^ 2)⁻¹ := by
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro e he
      have hdI : d ∈ Finset.Icc 1 x := by simpa [D] using hd
      have heI : e ∈ Finset.Icc 1 x := by simpa [D] using he
      have hdPos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hdI).1
      have hePos : 0 < e := lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp heI).1
      have hdNat : d ≠ 0 := hdPos.ne'
      have heNat : e ≠ 0 := hePos.ne'
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hdNat
      have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast heNat
      have hl0 : (d.lcm e : ℝ) ≠ 0 := by
        exact_mod_cast Nat.lcm_ne_zero hdNat heNat
      rw [pow_two, pow_two]
      field_simp [hd0, he0, hl0]
      exact_mod_cast (Nat.gcd_mul_lcm d e).symm.trans (mul_comm _ _)
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, ∑ g ∈ D,
          if g ∣ d ∧ g ∣ e then
            (g : ℝ) * ((d : ℝ) ^ 2)⁻¹ * ((e : ℝ) ^ 2)⁻¹ else 0 := by
      gcongr with d hd e he
      have hg0 : 0 < d.gcd e := Nat.gcd_pos_of_pos_left _ (mem_Icc.mp hd).1
      have hgmem : d.gcd e ∈ D := mem_Icc.mpr ⟨hg0,
        (Nat.gcd_le_left _ (mem_Icc.mp hd).1).trans (mem_Icc.mp hd).2⟩
      simpa [Nat.gcd_dvd_left, Nat.gcd_dvd_right] using
        (Finset.single_le_sum (s := D)
          (f := fun g ↦ if g ∣ d ∧ g ∣ e then
            (g : ℝ) * ((d : ℝ) ^ 2)⁻¹ * ((e : ℝ) ^ 2)⁻¹ else 0)
          (fun g hg ↦ by positivity) hgmem)
    _ = ∑ g ∈ D, (g : ℝ) *
          (∑ d ∈ D with g ∣ d, ((d : ℝ) ^ 2)⁻¹) ^ 2 := by
      have hreorder :
          (∑ d ∈ D, ∑ e ∈ D, ∑ g ∈ D,
            if g ∣ d ∧ g ∣ e then
              (g : ℝ) * ((d : ℝ) ^ 2)⁻¹ * ((e : ℝ) ^ 2)⁻¹ else 0) =
          ∑ g ∈ D, ∑ d ∈ D, ∑ e ∈ D,
            if g ∣ d ∧ g ∣ e then
              (g : ℝ) * ((d : ℝ) ^ 2)⁻¹ * ((e : ℝ) ^ 2)⁻¹ else 0 := by
        calc
          _ = ∑ d ∈ D, ∑ g ∈ D, ∑ e ∈ D,
              if g ∣ d ∧ g ∣ e then
                (g : ℝ) * ((d : ℝ) ^ 2)⁻¹ * ((e : ℝ) ^ 2)⁻¹ else 0 := by
            apply sum_congr rfl
            intro d hd
            exact Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hreorder]
      apply sum_congr rfl
      intro g hg
      simpa [D] using hw_sum_common_divisor_kernel x g
    _ ≤ ∑ g ∈ D, (g : ℝ) * (((g : ℝ) ^ 2)⁻¹ * hwZetaTwo) ^ 2 := by
      gcongr with g hg
      exact hw_sum_multiples_inv_sq_le x g (mem_Icc.mp hg).1
    _ ≤ ∑ g ∈ D, ((g : ℝ) ^ 2)⁻¹ * hwZetaTwo ^ 2 := by
      apply sum_le_sum
      intro g hg
      have hgI : g ∈ Finset.Icc 1 x := by simpa [D] using hg
      have hgPos : 0 < g := lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hgI).1
      have hgNat : g ≠ 0 := hgPos.ne'
      have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast hgNat
      have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (mem_Icc.mp hgI).1
      have heq : (g : ℝ) * (((g : ℝ) ^ 2)⁻¹ * hwZetaTwo) ^ 2 =
          (g : ℝ)⁻¹ * (((g : ℝ) ^ 2)⁻¹ * hwZetaTwo ^ 2) := by
        field_simp [hg0]
      rw [heq]
      calc
        (g : ℝ)⁻¹ * (((g : ℝ) ^ 2)⁻¹ * hwZetaTwo ^ 2) ≤
            1 * (((g : ℝ) ^ 2)⁻¹ * hwZetaTwo ^ 2) :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hg1) (by positivity)
        _ = ((g : ℝ) ^ 2)⁻¹ * hwZetaTwo ^ 2 := one_mul _
    _ ≤ hwZetaTwo * hwZetaTwo ^ 2 := by
      rw [← Finset.sum_mul]
      gcongr
      exact hw_sum_inv_sq_le_zetaTwo D
    _ = hwZetaTwo ^ 3 := by ring

private theorem hw_sigmaInv_eq_sum_dvd {x n : ℕ} (hn : n ∈ Finset.Icc 1 x) :
    hwSigmaInv n = ∑ d ∈ Finset.Icc 1 x, if d ∣ n then (d : ℝ)⁻¹ else 0 := by
  have hnPos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hn).1
  have hn0 : n ≠ 0 := hnPos.ne'
  have hdiv : n.divisors = (Finset.Icc 1 x).filter fun d ↦ d ∣ n := by
    ext d
    rw [Nat.mem_divisors]
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hnPos,
        (Nat.le_of_dvd hnPos hd).trans (mem_Icc.mp hn).2⟩, hd⟩
    · rintro ⟨⟨_, _⟩, hd⟩
      exact ⟨hd, hn0⟩
  rw [hwSigmaInv, hdiv, sum_filter]

private theorem hw_sigmaInv_sq_sum_le (x : ℕ) :
    (∑ n ∈ Finset.Icc 1 x, hwSigmaInv n ^ 2) ≤ x * hwZetaTwo ^ 3 := by
  let D := Finset.Icc 1 x
  have hexpand :
      (∑ n ∈ D, hwSigmaInv n ^ 2) =
        ∑ d ∈ D, ∑ e ∈ D,
          (#({n ∈ D | d ∣ n ∧ e ∣ n}) : ℝ) *
            (d : ℝ)⁻¹ * (e : ℝ)⁻¹ := by
    have hnexpand : ∀ n ∈ D,
        hwSigmaInv n ^ 2 = ∑ d ∈ D, ∑ e ∈ D,
          (if d ∣ n then (d : ℝ)⁻¹ else 0) *
            (if e ∣ n then (e : ℝ)⁻¹ else 0) := by
      intro n hn
      rw [hw_sigmaInv_eq_sum_dvd hn, pow_two, Finset.sum_mul_sum]
    rw [sum_congr rfl hnexpand]
    have hreorder :
        (∑ n ∈ D, ∑ d ∈ D, ∑ e ∈ D,
          (if d ∣ n then (d : ℝ)⁻¹ else 0) *
            (if e ∣ n then (e : ℝ)⁻¹ else 0)) =
        ∑ d ∈ D, ∑ e ∈ D, ∑ n ∈ D,
          (if d ∣ n then (d : ℝ)⁻¹ else 0) *
            (if e ∣ n then (e : ℝ)⁻¹ else 0) := by
      calc
        _ = ∑ d ∈ D, ∑ n ∈ D, ∑ e ∈ D,
            (if d ∣ n then (d : ℝ)⁻¹ else 0) *
              (if e ∣ n then (e : ℝ)⁻¹ else 0) := Finset.sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro d hd
          exact Finset.sum_comm
    rw [hreorder]
    apply sum_congr rfl
    intro d hd
    apply sum_congr rfl
    intro e he
    calc
      (∑ n ∈ D, (if d ∣ n then (d : ℝ)⁻¹ else 0) *
          (if e ∣ n then (e : ℝ)⁻¹ else 0)) =
          ∑ n ∈ D with d ∣ n ∧ e ∣ n, (d : ℝ)⁻¹ * (e : ℝ)⁻¹ := by
        rw [sum_filter]
        apply sum_congr rfl
        intro n hn
        by_cases hdvd : d ∣ n <;> by_cases hevd : e ∣ n <;> simp [hdvd, hevd]
      _ = (#({n ∈ D | d ∣ n ∧ e ∣ n}) : ℝ) *
          (d : ℝ)⁻¹ * (e : ℝ)⁻¹ := by simp; ring
  rw [hexpand]
  calc
    (∑ d ∈ D, ∑ e ∈ D,
      (#({n ∈ D | d ∣ n ∧ e ∣ n}) : ℝ) * (d : ℝ)⁻¹ * (e : ℝ)⁻¹) ≤
        ∑ d ∈ D, ∑ e ∈ D, (x : ℝ) * ((d : ℝ) * e * d.lcm e)⁻¹ := by
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro e he
      have hdI : d ∈ Finset.Icc 1 x := by simpa [D] using hd
      have heI : e ∈ Finset.Icc 1 x := by simpa [D] using he
      have hdPos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hdI).1
      have hePos : 0 < e := lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp heI).1
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hdPos.ne'
      have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast hePos.ne'
      have hl0 : (d.lcm e : ℝ) ≠ 0 := by
        exact_mod_cast Nat.lcm_ne_zero hdPos.ne' hePos.ne'
      rw [hw_card_common_multiples x d e]
      calc
        ((x / d.lcm e : ℕ) : ℝ) * (d : ℝ)⁻¹ * (e : ℝ)⁻¹ ≤
            ((x : ℝ) / d.lcm e) * (d : ℝ)⁻¹ * (e : ℝ)⁻¹ := by
          gcongr
          exact Nat.cast_div_le
        _ = (x : ℝ) * ((d : ℝ) * e * d.lcm e)⁻¹ := by
          field_simp [hd0, he0, hl0]
    _ = (x : ℝ) * (∑ d ∈ D, ∑ e ∈ D,
        ((d : ℝ) * e * d.lcm e)⁻¹) := by
      simp_rw [Finset.mul_sum]
    _ ≤ (x : ℝ) * hwZetaTwo ^ 3 := by
      gcongr
      simpa [D] using hw_divisor_kernel_le x

private theorem hw_sum_fin_succ {R : Type*} [AddCommMonoid R] (H : ℕ) (f : ℕ → R) :
    (∑ i : Fin H, f (i.val + 1)) = ∑ a ∈ Finset.Icc 1 H, f a := by
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ f (n + 1)) H]
  rw [show Finset.range H = Finset.Ico 0 H by simp]
  rw [Finset.sum_Ico_add' f 0 H 1]
  congr 1

private theorem hw_linearFiber_card_le (M : ℕ) (c : Fin 4 → ℤ)
    {i : Fin 4} (hi : c i ≠ 0) : #(hwLinearFiber M c) ≤ (2 * M + 1) ^ 3 := by
  let proj : (Fin 4 → Fin (2 * M + 1)) → (Fin 3 → Fin (2 * M + 1)) :=
    fun m j ↦ m (i.succAbove j)
  have hinj : Set.InjOn proj {m | m ∈ hwLinearFiber M c} := by
    intro x hx y hy hxy
    funext j
    by_cases hji : j = i
    · subst j
      have hxsum : ∑ j, c j * hwCentered M (x j) = 0 := by
        simpa [hwLinearFiber] using hx
      have hysum : ∑ j, c j * hwCentered M (y j) = 0 := by
        simpa [hwLinearFiber] using hy
      rw [Fin.sum_univ_succAbove (fun j ↦ c j * hwCentered M (x j)) i] at hxsum
      rw [Fin.sum_univ_succAbove (fun j ↦ c j * hwCentered M (y j)) i] at hysum
      have htail :
          (∑ j : Fin 3, c (i.succAbove j) * hwCentered M (x (i.succAbove j))) =
            ∑ j : Fin 3, c (i.succAbove j) * hwCentered M (y (i.succAbove j)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [show x (i.succAbove j) = y (i.succAbove j) from congrFun hxy j]
      have hcenter : hwCentered M (x i) = hwCentered M (y i) := by
        apply Int.eq_of_mul_eq_mul_left hi
        linarith
      apply Fin.ext
      dsimp [hwCentered] at hcenter
      omega
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hji
      exact congrFun hxy j
  calc
    #(hwLinearFiber M c) = #((hwLinearFiber M c).image proj) :=
      (Finset.card_image_iff.mpr hinj).symm
    _ ≤ Fintype.card (Fin 3 → Fin (2 * M + 1)) := Finset.card_le_univ _
    _ = (2 * M + 1) ^ 3 := by simp

private theorem hw_coordZero_card_le (H : ℕ) (i : Fin 4) :
    #(hwCoordZero H i) ≤ (2 * H + 1) ^ 3 := by
  let proj : (Fin 4 → Fin (2 * H + 1)) → (Fin 3 → Fin (2 * H + 1)) :=
    fun h j ↦ h (i.succAbove j)
  have hinj : Set.InjOn proj {h | h ∈ hwCoordZero H i} := by
    intro x hx y hy hxy
    funext j
    by_cases hji : j = i
    · subst j
      have hx0 : hwCentered H (x i) = 0 := by simpa [hwCoordZero] using hx
      have hy0 : hwCentered H (y i) = 0 := by simpa [hwCoordZero] using hy
      apply Fin.ext
      dsimp [hwCentered] at hx0 hy0
      omega
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hji
      exact congrFun hxy j
  calc
    #(hwCoordZero H i) = #((hwCoordZero H i).image proj) :=
      (Finset.card_image_iff.mpr hinj).symm
    _ ≤ Fintype.card (Fin 3 → Fin (2 * H + 1)) := Finset.card_le_univ _
    _ = (2 * H + 1) ^ 3 := by simp

private theorem hw_hasZero_card_le (H : ℕ) :
    #(hwHasZero H) ≤ 4 * (2 * H + 1) ^ 3 := by
  have hsub : hwHasZero H ⊆ Finset.univ.biUnion (hwCoordZero H) := by
    intro h hh
    rcases (Finset.mem_filter.mp hh).2 with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [hwCoordZero, hi]⟩
  calc
    #(hwHasZero H) ≤ #(Finset.univ.biUnion (hwCoordZero H)) := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin 4, #(hwCoordZero H i) := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin 4, (2 * H + 1) ^ 3 := by
      gcongr with i
      exact hw_coordZero_card_le H i
    _ = 4 * (2 * H + 1) ^ 3 := by simp

private theorem hw_sum_signed_gcd_inv_max_le (H n : ℕ) (hn : n ≠ 0) :
    (∑ h₁ : hwSigned H, ∑ h₂ : hwSigned H,
      if (h₁.2.val + 1).gcd (h₂.2.val + 1) ∣ n then
        ((h₁.2.val + 1).gcd (h₂.2.val + 1) : ℝ) /
          max (h₁.2.val + 1) (h₂.2.val + 1) else 0) ≤
      8 * H * hwSigmaInv n := by
  simp_rw [Fintype.sum_prod_type]
  rw [show (∑ _s₁ : Fin 2, ∑ i : Fin H, ∑ _s₂ : Fin 2, ∑ j : Fin H,
      if (i.val + 1).gcd (j.val + 1) ∣ n then
        ((i.val + 1).gcd (j.val + 1) : ℝ) / max (i.val + 1) (j.val + 1) else 0) =
      4 * (∑ i : Fin H, ∑ j : Fin H,
        if (i.val + 1).gcd (j.val + 1) ∣ n then
          ((i.val + 1).gcd (j.val + 1) : ℝ) /
            max (i.val + 1) (j.val + 1) else 0) by
    simp only [Fin.sum_univ_two]
    simp_rw [Finset.sum_add_distrib]
    ring]
  rw [show (∑ i : Fin H, ∑ j : Fin H,
      if (i.val + 1).gcd (j.val + 1) ∣ n then
        ((i.val + 1).gcd (j.val + 1) : ℝ) / max (i.val + 1) (j.val + 1) else 0) =
      ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
        if a.gcd b ∣ n then (a.gcd b : ℝ) / max a b else 0 by
    rw [hw_sum_fin_succ H (fun a ↦ ∑ j : Fin H,
      if a.gcd (j.val + 1) ∣ n then (a.gcd (j.val + 1) : ℝ) /
        max a (j.val + 1) else 0)]
    apply sum_congr rfl
    intro a ha
    rw [hw_sum_fin_succ H (fun b ↦ if a.gcd b ∣ n then
      (a.gcd b : ℝ) / max a b else 0)]]
  nlinarith [hw_sum_gcd_inv_max_le H n hn]

private theorem hw_centered_natAbs_le (M : ℕ) (x : Fin (2 * M + 1)) :
    (hwCentered M x).natAbs ≤ M := by
  by_cases hx : x.val ≤ M
  · rw [hwCentered, Int.natAbs_natCast_sub_natCast_of_le hx]
    omega
  · rw [hwCentered, Int.natAbs_natCast_sub_natCast_of_ge (Nat.le_of_not_ge hx)]
    have hxlt := x.isLt
    omega

private theorem hw_centeredFourTerm_card_eq_sum (H M : ℕ) :
    #(hwCenteredFourTerm H M) =
      ∑ h : Fin 4 → Fin (2 * H + 1),
        #(hwLinearFiber M fun i ↦ hwCentered H (h i)) := by
  rw [hwCenteredFourTerm, Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  rw [hwLinearFiber, Finset.card_filter]

private theorem hw_centeredFourNonzero_card_eq_sum (H M : ℕ) :
    #(hwCenteredFourNonzero H M) =
      ∑ h : Fin 4 → Fin (2 * H + 1),
        if ∀ i, hwCentered H (h i) ≠ 0 then
          #(hwLinearFiber M fun i ↦ hwCentered H (h i)) else 0 := by
  rw [hwCenteredFourNonzero, Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  rw [hwLinearFiber, Finset.card_filter]
  by_cases hh : ∀ i, hwCentered H (h i) ≠ 0
  · rw [ite_eq_left hh]
    apply Finset.sum_congr rfl
    intro m _
    change (if (∑ i, hwCentered H (h i) * hwCentered M (m i) = 0) ∧
        ∀ i, hwCentered H (h i) ≠ 0 then 1 else 0) =
      if ∑ i, hwCentered H (h i) * hwCentered M (m i) = 0 then 1 else 0
    by_cases heq : ∑ i, hwCentered H (h i) * hwCentered M (m i) = 0 <;>
      simp [heq, hh]
  · rw [ite_eq_right hh]
    apply Finset.sum_eq_zero
    intro m _
    have hcond : ¬(∑ i, hwCentered H (h i) * hwCentered M (m i) = 0 ∧
        ∀ i, hwCentered H (h i) ≠ 0) := fun heq ↦ hh heq.2
    rw [ite_eq_right hcond]

private theorem hw_packCenteredNonzero_injective (H M : ℕ) :
    Function.Injective (hwPackCenteredNonzero H M) := by
  intro p q hpq
  apply Subtype.ext
  apply Prod.ext
  · funext i
    fin_cases i
    · have h := congrArg (fun z ↦ z.1.1.1) hpq
      dsimp [hwPackCenteredNonzero] at h
      exact congrArg Subtype.val ((hwSignedEquivCentered H).symm.injective h)
    · have h := congrArg (fun z ↦ z.1.1.2) hpq
      dsimp [hwPackCenteredNonzero] at h
      exact congrArg Subtype.val ((hwSignedEquivCentered H).symm.injective h)
    · have h := congrArg (fun z ↦ z.2.1.1) hpq
      dsimp [hwPackCenteredNonzero] at h
      exact congrArg Subtype.val ((hwSignedEquivCentered H).symm.injective h)
    · have h := congrArg (fun z ↦ z.2.1.2) hpq
      dsimp [hwPackCenteredNonzero] at h
      exact congrArg Subtype.val ((hwSignedEquivCentered H).symm.injective h)
  · funext i
    fin_cases i
    · exact congrArg (fun z ↦ z.1.2.1) hpq
    · exact congrArg (fun z ↦ z.1.2.2) hpq
    · exact congrArg (fun z ↦ z.2.2.1) hpq
    · exact congrArg (fun z ↦ z.2.2.2) hpq

private theorem hw_centered_eq_zero_iff (H : ℕ) (x : Fin (2 * H + 1)) :
    hwCentered H x = 0 ↔ x = ⟨H, by omega⟩ := by
  constructor
  · intro hx
    apply Fin.ext
    change x.val = H
    dsimp [hwCentered] at hx
    omega
  · rintro rfl
    change ((H : ℕ) : ℤ) - H = 0
    simp

private theorem hw_pairCount_eq (H M : ℕ) (n : ℤ) :
    hwPairCount H M n = ∑ h₁ : hwSigned H, ∑ h₂ : hwSigned H,
      #(hwPairFiber M (hwSignedVal H h₁) (hwSignedVal H h₂) n) := by
  rw [hwPairCount, Finset.card_filter]
  simp_rw [Fintype.sum_prod_type]
  simp only [hwPairFiber, Finset.card_filter, Fintype.sum_prod_type, hwPairVal]
  rfl

private theorem hw_pairVal_natAbs_le (H M : ℕ) (p : hwPairData H M) :
    (hwPairVal H M p).natAbs ≤ 2 * H * M := by
  calc
    (hwPairVal H M p).natAbs ≤
        (hwSignedVal H p.1.1 * hwCentered M p.2.1).natAbs +
          (hwSignedVal H p.1.2 * hwCentered M p.2.2).natAbs := by
      exact Int.natAbs_add_le _ _
    _ = (hwSignedVal H p.1.1).natAbs * (hwCentered M p.2.1).natAbs +
          (hwSignedVal H p.1.2).natAbs * (hwCentered M p.2.2).natAbs := by
      simp only [Int.natAbs_mul]
    _ ≤ H * M + H * M := by
      gcongr
      · exact hw_signedVal_natAbs_le H p.1.1
      · exact hw_centered_natAbs_le M p.2.1
      · exact hw_signedVal_natAbs_le H p.1.2
      · exact hw_centered_natAbs_le M p.2.2
    _ = 2 * H * M := by ring

private theorem hw_fourTermCount_eq (H M : ℕ) :
    hwFourTermCount H M =
      ∑ n ∈ Finset.Icc (-(2 * H * M : ℕ) : ℤ) (2 * H * M : ℕ),
        hwPairCount H M n * hwPairCount H M (-n) := by
  let D := (Finset.univ : Finset (hwPairData H M))
  let T := Finset.Icc (-(2 * H * M : ℕ) : ℤ) (2 * H * M : ℕ)
  have hmap : ∀ p ∈ D, hwPairVal H M p ∈ T := by
    intro p hp
    simp only [T, Finset.mem_Icc]
    have h := hw_pairVal_natAbs_le H M p
    omega
  rw [hwFourTermCount, Finset.card_filter, Fintype.sum_prod_type]
  change (∑ p ∈ D, ∑ q ∈ D,
    if hwPairVal H M p + hwPairVal H M q = 0 then 1 else 0) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmap
    (fun p ↦ ∑ q ∈ D, if hwPairVal H M p + hwPairVal H M q = 0 then 1 else 0)]
  apply Finset.sum_congr rfl
  intro n hn
  calc
    (∑ p ∈ D with hwPairVal H M p = n,
        ∑ q ∈ D, if hwPairVal H M p + hwPairVal H M q = 0 then 1 else 0) =
        ∑ _p ∈ D with hwPairVal H M _p = n, hwPairCount H M (-n) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
      change (∑ q : hwPairData H M,
        if n + hwPairVal H M q = 0 then 1 else 0) = hwPairCount H M (-n)
      rw [hwPairCount, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro q hq
      split_ifs <;> omega
    _ = hwPairCount H M n * hwPairCount H M (-n) := by
      simp [hwPairCount, D]

private theorem hw_pairFiber_card_le_fin (M : ℕ) {h₁ h₂ n : ℤ} (hh₁ : h₁ ≠ 0) :
    #(hwPairFiber M h₁ h₂ n) ≤ 2 * M + 1 := by
  have hproj : Set.InjOn Prod.snd {x | x ∈ hwPairFiber M h₁ h₂ n} := by
    intro x hx y hy hxy
    apply Prod.ext
    · have hx' : h₁ * hwCentered M x.1 + h₂ * hwCentered M x.2 = n := by
        simpa [hwPairFiber] using hx
      have hy' : h₁ * hwCentered M y.1 + h₂ * hwCentered M y.2 = n := by
        simpa [hwPairFiber] using hy
      rw [hxy] at hx'
      have hm : h₁ * hwCentered M x.1 = h₁ * hwCentered M y.1 := by
        linarith [hy']
      have hc := Int.eq_of_mul_eq_mul_left hh₁ hm
      apply Fin.ext
      dsimp [hwCentered] at hc
      omega
    · exact hxy
  have hcard : #(hwPairFiber M h₁ h₂ n) =
      #((hwPairFiber M h₁ h₂ n).image Prod.snd) :=
    (card_image_iff.mpr hproj).symm
  rw [hcard]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

private theorem hw_sum_int_natAbs_le (B : ℕ) (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) :
    (∑ n ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) with n ≠ 0, F n.natAbs) ≤
      2 * ∑ a ∈ Finset.Icc 1 B, F a := by
  let S := (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun n ↦ n ≠ 0
  let T := Finset.Icc 1 B
  have hmap : ∀ n ∈ S, n.natAbs ∈ T := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hbounds := Finset.mem_Icc.mp hn'.1
    change n.natAbs ∈ Finset.Icc 1 B
    rw [Finset.mem_Icc]
    constructor
    · exact Int.natAbs_pos.mpr hn'.2
    · rcases Int.natAbs_eq n with h | h
      · omega
      · omega
  change (∑ n ∈ S, F n.natAbs) ≤ 2 * ∑ a ∈ T, F a
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun n ↦ F n.natAbs)]
  calc
    (∑ a ∈ T, ∑ n ∈ S with n.natAbs = a, F n.natAbs) =
        ∑ a ∈ T, (#({n ∈ S | n.natAbs = a}) : ℝ) * F a := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_congr rfl (fun n hn ↦ by rw [(Finset.mem_filter.mp hn).2])]
      simp
    _ ≤ ∑ a ∈ T, 2 * F a := by
      gcongr with a ha
      · exact hF a
      · have hsub : {n ∈ S | n.natAbs = a} ⊆ ({(a : ℤ), -(a : ℤ)} : Finset ℤ) := by
          intro n hn
          have hnabs := (Finset.mem_filter.mp hn).2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases Int.natAbs_eq n with h | h
          · left
            simpa only [hnabs] using h
          · right
            simpa only [hnabs] using h
        have hc₁ := card_insert_le (a : ℤ) ({-(a : ℤ)} : Finset ℤ)
        have hc₂ : #({-(a : ℤ)} : Finset ℤ) = 1 := card_singleton _
        exact_mod_cast (card_le_card hsub).trans (by omega)
    _ = 2 * ∑ a ∈ T, F a := by rw [Finset.mul_sum]

private theorem hw_sigmaInv_nonneg (n : ℕ) : 0 ≤ hwSigmaInv n := by
  exact sum_nonneg fun d _ ↦ inv_nonneg.mpr (Nat.cast_nonneg d)

lemma hw_packCenteredNonzero_mem (H M : ℕ)
    (p : {p // p ∈ hwCenteredFourNonzero H M}) :
    hwPackCenteredNonzero H M p ∈
      (Finset.univ : Finset (hwPairData H M × hwPairData H M)).filter fun q ↦
        hwPairVal H M q.1 + hwPairVal H M q.2 = 0 := by
  have hs (i : Fin 4) :
      hwSignedVal H ((hwSignedEquivCentered H).symm
        ⟨p.1.1 i, (Finset.mem_filter.mp p.2).2.2 i⟩) =
        hwCentered H (p.1.1 i) := by
    rw [← hw_centered_signedToCentered]
    have he := (hwSignedEquivCentered H).apply_symm_apply
      ⟨p.1.1 i, (Finset.mem_filter.mp p.2).2.2 i⟩
    exact congrArg (fun z ↦ hwCentered H z.1) he
  have hp := (Finset.mem_filter.mp p.2).2.1
  simp only [Fin.sum_univ_succ] at hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp [hwPackCenteredNonzero, hwPairVal]
  rw [hs, hs, hs, hs]
  ring_nf at hp ⊢
  exact hp

lemma hw_centeredFourNonzero_card_le (H M : ℕ) :
    #(hwCenteredFourNonzero H M) ≤ hwFourTermCount H M := by
  let S := {p // p ∈ hwCenteredFourNonzero H M}
  let f : S → hwPairData H M × hwPairData H M := hwPackCenteredNonzero H M
  have himage : (Finset.univ : Finset S).image f ⊆
      (Finset.univ : Finset (hwPairData H M × hwPairData H M)).filter fun q ↦
        hwPairVal H M q.1 + hwPairVal H M q.2 = 0 := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
    exact hw_packCenteredNonzero_mem H M p
  calc
    #(hwCenteredFourNonzero H M) = Fintype.card S := by
      dsimp [S]
      rw [Fintype.card_subtype]
      simp
    _ = #((Finset.univ : Finset S).image f) := by
      calc
        Fintype.card S = #(Finset.univ : Finset S) := by simp
        _ = #((Finset.univ : Finset S).image f) :=
          (Finset.card_image_of_injective Finset.univ
            (hw_packCenteredNonzero_injective H M)).symm
    _ ≤ #((Finset.univ : Finset (hwPairData H M × hwPairData H M)).filter fun q ↦
        hwPairVal H M q.1 + hwPairVal H M q.2 = 0) := Finset.card_le_card himage
    _ = hwFourTermCount H M := rfl

lemma hw_centeredFourTerm_card_le (H M : ℕ) :
    #(hwCenteredFourTerm H M) ≤
      hwFourTermCount H M + (2 * M + 1) ^ 4 +
        4 * (2 * H + 1) ^ 3 * (2 * M + 1) ^ 3 := by
  let F : (Fin 4 → Fin (2 * H + 1)) → ℕ := fun h ↦
    #(hwLinearFiber M fun i ↦ hwCentered H (h i))
  let P : (Fin 4 → Fin (2 * H + 1)) → Prop := fun h ↦
    ∀ i, hwCentered H (h i) ≠ 0
  let Q : (Fin 4 → Fin (2 * H + 1)) → Prop := fun h ↦
    ∃ i, hwCentered H (h i) = 0
  have hpart (h : Fin 4 → Fin (2 * H + 1)) :
      F h = (if P h then F h else 0) + if Q h then F h else 0 := by
    by_cases hp : P h
    · have hq : ¬Q h := fun hq ↦ by
        obtain ⟨i, hi⟩ := hq
        exact hp i hi
      simp [hp, hq]
    · have hq : Q h := by
        simp only [P, not_forall, not_ne_iff] at hp
        exact hp
      simp [hp, hq]
  have hzeroSum :
      (∑ h : Fin 4 → Fin (2 * H + 1),
        if ∀ i, hwCentered H (h i) = 0 then (2 * M + 1) ^ 4 else 0) =
          (2 * M + 1) ^ 4 := by
    let z : Fin (2 * H + 1) := ⟨H, by omega⟩
    have hall (h : Fin 4 → Fin (2 * H + 1)) :
        (∀ i, hwCentered H (h i) = 0) ↔ h = fun _ ↦ z := by
      constructor
      · intro hh
        funext i
        simpa [z] using (hw_centered_eq_zero_iff H (h i)).mp (hh i)
      · rintro rfl i
        simp [z, hwCentered]
    simp_rw [hall]
    simp
  have hhasZeroSum :
      (∑ h : Fin 4 → Fin (2 * H + 1),
        if Q h then (2 * M + 1) ^ 3 else 0) =
          #(hwHasZero H) * (2 * M + 1) ^ 3 := by
    change (∑ h : Fin 4 → Fin (2 * H + 1),
      if ∃ i, hwCentered H (h i) = 0 then (2 * M + 1) ^ 3 else 0) = _
    rw [← Finset.sum_filter]
    simp [hwHasZero]
  have hbad :
      (∑ h : Fin 4 → Fin (2 * H + 1), if Q h then F h else 0) ≤
        (2 * M + 1) ^ 4 + #(hwHasZero H) * (2 * M + 1) ^ 3 := by
    calc
      (∑ h : Fin 4 → Fin (2 * H + 1), if Q h then F h else 0) ≤
          ∑ h : Fin 4 → Fin (2 * H + 1),
            ((if ∀ i, hwCentered H (h i) = 0 then (2 * M + 1) ^ 4 else 0) +
              if Q h then (2 * M + 1) ^ 3 else 0) := by
        apply Finset.sum_le_sum
        intro h _
        by_cases hq : Q h
        · rw [ite_eq_left hq, ite_eq_left hq]
          by_cases hall : ∀ i, hwCentered H (h i) = 0
          · rw [ite_eq_left hall]
            exact (Finset.card_le_univ _).trans (by simp)
          · rw [ite_eq_right hall, zero_add]
            simp only [not_forall] at hall
            obtain ⟨i, hi⟩ := hall
            exact hw_linearFiber_card_le M (fun i ↦ hwCentered H (h i)) hi
        · rw [ite_eq_right hq]
          omega
      _ = (2 * M + 1) ^ 4 + #(hwHasZero H) * (2 * M + 1) ^ 3 := by
        rw [Finset.sum_add_distrib, hzeroSum, hhasZeroSum]
  rw [hw_centeredFourTerm_card_eq_sum]
  calc
    (∑ h : Fin 4 → Fin (2 * H + 1), F h) =
        (∑ h : Fin 4 → Fin (2 * H + 1), if P h then F h else 0) +
          ∑ h : Fin 4 → Fin (2 * H + 1), if Q h then F h else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h _
      exact hpart h
    _ ≤ #(hwCenteredFourNonzero H M) +
        ((2 * M + 1) ^ 4 + #(hwHasZero H) * (2 * M + 1) ^ 3) := by
      rw [hw_centeredFourNonzero_card_eq_sum]
      exact Nat.add_le_add le_rfl hbad
    _ ≤ hwFourTermCount H M + (2 * M + 1) ^ 4 +
        4 * (2 * H + 1) ^ 3 * (2 * M + 1) ^ 3 := by
      have hnonzero := hw_centeredFourNonzero_card_le H M
      have hzero := Nat.mul_le_mul_right ((2 * M + 1) ^ 3) (hw_hasZero_card_le H)
      omega

lemma hw_pairCount_zero_le (H M : ℕ) :
    hwPairCount H M 0 ≤ 4 * H ^ 2 * (2 * M + 1) := by
  rw [hw_pairCount_eq]
  calc
    (∑ h₁ : hwSigned H, ∑ h₂ : hwSigned H,
        #(hwPairFiber M (hwSignedVal H h₁) (hwSignedVal H h₂) 0)) ≤
        ∑ _h₁ : hwSigned H, ∑ _h₂ : hwSigned H, (2 * M + 1) := by
      gcongr with h₁ h₂
      exact hw_pairFiber_card_le_fin M (hw_signedVal_ne_zero H h₁)
    _ = 4 * H ^ 2 * (2 * M + 1) := by
      simp [hwSigned]
      ring

lemma hw_pairCount_real_le (H M : ℕ) (hHM : H ≤ M) {n : ℤ} (hn : n ≠ 0) :
    (hwPairCount H M n : ℝ) ≤
      32 * H * (M + 1) * hwSigmaInv n.natAbs := by
  have hnabs : n.natAbs ≠ 0 := (Int.natAbs_pos.mpr hn).ne'
  calc
    (hwPairCount H M n : ℝ) =
        ∑ h₁ : hwSigned H, ∑ h₂ : hwSigned H,
          (#(hwPairFiber M (hwSignedVal H h₁) (hwSignedVal H h₂) n) : ℝ) := by
      rw [hw_pairCount_eq]
      push_cast
      rfl
    _ ≤ ∑ h₁ : hwSigned H, ∑ h₂ : hwSigned H,
        4 * (M + 1) *
          (if (h₁.2.val + 1).gcd (h₂.2.val + 1) ∣ n.natAbs then
            ((h₁.2.val + 1).gcd (h₂.2.val + 1) : ℝ) /
              max (h₁.2.val + 1) (h₂.2.val + 1) else 0) := by
      gcongr with h₁ h₂
      exact hw_pairFiber_card_real_le H M hHM h₁ h₂ n
    _ = 4 * (M + 1) * (∑ h₁ : hwSigned H, ∑ h₂ : hwSigned H,
        if (h₁.2.val + 1).gcd (h₂.2.val + 1) ∣ n.natAbs then
          ((h₁.2.val + 1).gcd (h₂.2.val + 1) : ℝ) /
            max (h₁.2.val + 1) (h₂.2.val + 1) else 0) := by
      simp_rw [Finset.mul_sum]
    _ ≤ 4 * (M + 1) * (8 * H * hwSigmaInv n.natAbs) := by
      gcongr
      exact hw_sum_signed_gcd_inv_max_le H n.natAbs hnabs
    _ = 32 * H * (M + 1) * hwSigmaInv n.natAbs := by ring

lemma hw_fourTermCount_real_le (H M : ℕ) (hH : 0 < H) (hHM : H ≤ M) :
    (hwFourTermCount H M : ℝ) ≤
      (144 + 16384 * hwZetaTwo ^ 3) * (H * M) ^ 3 := by
  let B := 2 * H * M
  let T := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hM : 0 < M := hH.trans_le hHM
  have hcast : (hwFourTermCount H M : ℝ) =
      ∑ n ∈ T, (hwPairCount H M n : ℝ) * hwPairCount H M (-n) := by
    rw [hw_fourTermCount_eq]
    push_cast
    rfl
  have hz : {n ∈ T | n = 0} = {0} := by
    ext n
    simp only [mem_filter, mem_singleton, T, mem_Icc]
    constructor
    · exact fun h ↦ h.2
    · intro h
      subst n
      constructor <;> omega
  have hsplit :
      (∑ n ∈ T, (hwPairCount H M n : ℝ) * hwPairCount H M (-n)) =
        (hwPairCount H M 0 : ℝ) ^ 2 +
          ∑ n ∈ T with n ≠ 0,
            (hwPairCount H M n : ℝ) * hwPairCount H M (-n) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := T) (p := fun n ↦ n ≠ 0)]
    simp only [not_ne_iff]
    rw [hz]
    simp [add_comm, pow_two]
  have hzeroBase : (hwPairCount H M 0 : ℝ) ≤ 12 * H ^ 2 * M := by
    have hnat : 4 * H ^ 2 * (2 * M + 1) ≤ 12 * H ^ 2 * M := by
      calc
        4 * H ^ 2 * (2 * M + 1) ≤ 4 * H ^ 2 * (3 * M) := by
          gcongr
          omega
        _ = 12 * H ^ 2 * M := by ring
    exact_mod_cast (hw_pairCount_zero_le H M).trans hnat
  have hzero : (hwPairCount H M 0 : ℝ) ^ 2 ≤ 144 * (H * M) ^ 3 := by
    calc
      (hwPairCount H M 0 : ℝ) ^ 2 ≤ (12 * H ^ 2 * M : ℝ) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) hzeroBase 2
      _ = (144 * (H : ℝ) ^ 3 * M ^ 2) * H := by ring
      _ ≤ (144 * (H : ℝ) ^ 3 * M ^ 2) * M := by
        gcongr
      _ = 144 * (H * M) ^ 3 := by ring
  have hpair (n : ℤ) (hn : n ≠ 0) :
      (hwPairCount H M n : ℝ) ≤
        64 * H * M * hwSigmaInv n.natAbs := by
    calc
      (hwPairCount H M n : ℝ) ≤
          32 * H * (M + 1) * hwSigmaInv n.natAbs :=
        hw_pairCount_real_le H M hHM hn
      _ ≤ 32 * H * (2 * M) * hwSigmaInv n.natAbs := by
        apply mul_le_mul_of_nonneg_right _ (hw_sigmaInv_nonneg n.natAbs)
        gcongr
        exact_mod_cast (by omega : M + 1 ≤ 2 * M)
      _ = 64 * H * M * hwSigmaInv n.natAbs := by ring
  have hpoint (n : ℤ) (hn : n ≠ 0) :
      (hwPairCount H M n : ℝ) * hwPairCount H M (-n) ≤
        4096 * H ^ 2 * M ^ 2 * hwSigmaInv n.natAbs ^ 2 := by
    have hnneg : -n ≠ 0 := by simpa using hn
    have h₁ := hpair n hn
    have h₂ := hpair (-n) hnneg
    rw [Int.natAbs_neg] at h₂
    calc
      (hwPairCount H M n : ℝ) * hwPairCount H M (-n) ≤
          (64 * H * M * hwSigmaInv n.natAbs) *
            (64 * H * M * hwSigmaInv n.natAbs) := by
        exact mul_le_mul h₁ h₂ (by positivity)
          (mul_nonneg (by positivity) (hw_sigmaInv_nonneg n.natAbs))
      _ = 4096 * H ^ 2 * M ^ 2 * hwSigmaInv n.natAbs ^ 2 := by ring
  have hnonzero :
      (∑ n ∈ T with n ≠ 0,
        (hwPairCount H M n : ℝ) * hwPairCount H M (-n)) ≤
          16384 * (H * M) ^ 3 * hwZetaTwo ^ 3 := by
    calc
      (∑ n ∈ T with n ≠ 0,
        (hwPairCount H M n : ℝ) * hwPairCount H M (-n)) ≤
          ∑ n ∈ T with n ≠ 0,
            4096 * H ^ 2 * M ^ 2 * hwSigmaInv n.natAbs ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        exact hpoint n (mem_filter.mp hn).2
      _ = 4096 * H ^ 2 * M ^ 2 *
          (∑ n ∈ T with n ≠ 0, hwSigmaInv n.natAbs ^ 2) := by
        rw [Finset.mul_sum]
      _ ≤ 4096 * H ^ 2 * M ^ 2 *
          (2 * ∑ a ∈ Finset.Icc 1 B, hwSigmaInv a ^ 2) := by
        gcongr
        simpa [T] using hw_sum_int_natAbs_le B (fun a ↦ hwSigmaInv a ^ 2)
          (fun a ↦ sq_nonneg _)
      _ ≤ 4096 * H ^ 2 * M ^ 2 * (2 * (B * hwZetaTwo ^ 3)) := by
        gcongr
        exact hw_sigmaInv_sq_sum_le B
      _ = 16384 * (H * M) ^ 3 * hwZetaTwo ^ 3 := by
        dsimp [B]
        push_cast
        ring
  rw [hcast, hsplit]
  calc
    (hwPairCount H M 0 : ℝ) ^ 2 +
        ∑ n ∈ T with n ≠ 0,
          (hwPairCount H M n : ℝ) * hwPairCount H M (-n) ≤
      144 * (H * M) ^ 3 + 16384 * (H * M) ^ 3 * hwZetaTwo ^ 3 :=
        add_le_add hzero hnonzero
    _ = (144 + 16384 * hwZetaTwo ^ 3) * (H * M) ^ 3 := by ring

lemma hw_exists_fourTermCount_bound :
    ∃ C : ℕ, 0 < C ∧ ∀ H M : ℕ, 0 < H → H ≤ M →
      hwFourTermCount H M ≤ C * (H * M) ^ 3 := by
  let R : ℝ := 144 + 16384 * hwZetaTwo ^ 3
  let C := ⌈R⌉₊
  have hR : 0 < R := by
    dsimp [R]
    have hz3 : 0 ≤ hwZetaTwo ^ 3 := pow_nonneg hw_zetaTwo_nonneg 3
    nlinarith
  refine ⟨C, Nat.ceil_pos.mpr hR, ?_⟩
  intro H M hH hHM
  have hmain := hw_fourTermCount_real_le H M hH hHM
  have hceil : R ≤ (C : ℝ) := Nat.le_ceil R
  have hpow : (0 : ℝ) ≤ (H * M : ℕ) ^ 3 := by positivity
  have hbound : (hwFourTermCount H M : ℝ) ≤ (C : ℝ) * ((H * M : ℕ) : ℝ) ^ 3 := by
    calc
      (hwFourTermCount H M : ℝ) ≤ R * ((H * M : ℕ) : ℝ) ^ 3 := by
        simpa [R] using hmain
      _ ≤ (C : ℝ) * ((H * M : ℕ) : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right hceil hpow
  exact_mod_cast hbound

end MathlibExt.NumberTheory.HilbertWaringWanted
