module
import all Def.NumberTheory.HilbertWaring
import all Def.NumberTheory.HilbertWaring.Part5
import all Def.NumberTheory.HilbertWaring.Part6
import all Def.NumberTheory.HilbertWaring.Part7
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
public import Def.NumberTheory.HilbertWaring.Part7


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
private lemma hw_centered_toCentered (M : ℕ) (z : ℤ) (hz : z.natAbs ≤ M) :
    hwCentered M (hwToCentered M z hz) = z := by
  have hnzle : -z ≤ ((-z).natAbs : ℤ) := Int.le_natAbs
  rw [Int.natAbs_neg] at hnzle
  have habs : (z.natAbs : ℤ) ≤ M := by exact_mod_cast hz
  have hlo : -(M : ℤ) ≤ z := by omega
  have hz0 : 0 ≤ z + M := by omega
  simp [hwCentered, hwToCentered, Int.toNat_of_nonneg hz0]

private lemma hw_quadraticMap_mem (c N : ℕ) (a : Fin 3 → ℤ)
    (ha : hwCoeffBound 2 c N a)
    (p : {p // p ∈ hwMomentFinset 4 N (hwPolyEval 2 a)}) :
    hwQuadraticMap c N a ha p ∈ hwCenteredFourTerm N (3 * c * N) := by
  have hfactor (i : Fin 4) :
      hwPolyEval 2 a (p.1.1 i) - hwPolyEval 2 a (p.1.2 i) =
        ((p.1.1 i).val - (p.1.2 i).val) *
          (a 2 * ((p.1.1 i).val + (p.1.2 i).val) + a 1) := by
    simp [hwPolyEval, Fin.sum_univ_succ]
    ring
  have hsum : ∑ i,
      (hwPolyEval 2 a (p.1.1 i) - hwPolyEval 2 a (p.1.2 i)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hp := (Finset.mem_filter.mp p.2).2
    simpa [hwTupleSum] using sub_eq_zero.mpr hp
  simp only [hwCenteredFourTerm, Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp [hwQuadraticMap]
  simp_rw [hw_centered_toCentered]
  simp_rw [← hfactor]
  exact hsum

private lemma hw_quadraticMap_injective (c N : ℕ) (a : Fin 3 → ℤ)
    (ha : hwCoeffBound 2 c N a) (ha₂ : a 2 ≠ 0) :
    Function.Injective (hwQuadraticMap c N a ha) := by
  intro p q hpq
  apply Subtype.ext
  apply Prod.ext <;> funext i
  · have hhenc := congrFun (congrArg Prod.fst hpq) i
    have hmenc := congrFun (congrArg Prod.snd hpq) i
    have hh := congrArg (hwCentered N) hhenc
    have hm := congrArg (hwCentered (3 * c * N)) hmenc
    simp only [hwQuadraticMap, hw_centered_toCentered] at hh hm
    have hmul : a 2 * ((p.1.1 i).val + (p.1.2 i).val) =
        a 2 * ((q.1.1 i).val + (q.1.2 i).val) := by linarith
    have hs := Int.eq_of_mul_eq_mul_left ha₂ hmul
    apply Fin.ext
    omega
  · have hhenc := congrFun (congrArg Prod.fst hpq) i
    have hmenc := congrFun (congrArg Prod.snd hpq) i
    have hh := congrArg (hwCentered N) hhenc
    have hm := congrArg (hwCentered (3 * c * N)) hmenc
    simp only [hwQuadraticMap, hw_centered_toCentered] at hh hm
    have hmul : a 2 * ((p.1.1 i).val + (p.1.2 i).val) =
        a 2 * ((q.1.1 i).val + (q.1.2 i).val) := by linarith
    have hs := Int.eq_of_mul_eq_mul_left ha₂ hmul
    apply Fin.ext
    omega

private lemma hw_quadratic_moment_le_centered (c N : ℕ) (a : Fin 3 → ℤ)
    (ha : hwCoeffBound 2 c N a) (ha₂ : a 2 ≠ 0) :
    #(hwMomentFinset 4 N (hwPolyEval 2 a)) ≤ #(hwCenteredFourTerm N (3 * c * N)) := by
  let S := {p // p ∈ hwMomentFinset 4 N (hwPolyEval 2 a)}
  let f : S → (Fin 4 → Fin (2 * N + 1)) ×
      (Fin 4 → Fin (2 * (3 * c * N) + 1)) := hwQuadraticMap c N a ha
  have himage : (Finset.univ : Finset S).image f ⊆ hwCenteredFourTerm N (3 * c * N) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
    exact hw_quadraticMap_mem c N a ha p
  calc
    #(hwMomentFinset 4 N (hwPolyEval 2 a)) = Fintype.card S := by
      dsimp [S]
      rw [Fintype.card_subtype]
      simp
    _ = #((Finset.univ : Finset S).image f) := by
      calc
        Fintype.card S = #(Finset.univ : Finset S) := by simp
        _ = #((Finset.univ : Finset S).image f) :=
          (Finset.card_image_of_injective Finset.univ
            (hw_quadraticMap_injective c N a ha ha₂)).symm
    _ ≤ #(hwCenteredFourTerm N (3 * c * N)) := Finset.card_le_card himage


lemma hw_quadratic_moment_bound (c : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (N : ℕ) (a : Fin 3 → ℤ), 0 < N →
      hwCoeffBound 2 c N a → a 2 ≠ 0 →
        #(hwMomentFinset 4 N (hwPolyEval 2 a)) ≤ C * N ^ 6 := by
  obtain ⟨C₀, hC₀, hfour⟩ := hw_exists_fourTermCount_bound
  let D := 3 * c
  let E := 2 * D + 1
  let C := C₀ * D ^ 3 + E ^ 4 + 108 * E ^ 3
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro N a hN ha ha₂
  have hc : 0 < c := by
    have hbound := ha (2 : Fin 3)
    have hpos := Int.natAbs_pos.mpr ha₂
    norm_num at hbound
    omega
  have hD : 0 < D := by dsimp [D]; positivity
  have hNM : N ≤ D * N := by
    apply Nat.le_mul_of_pos_left
    exact hD
  have htwoN : 2 * N + 1 ≤ 3 * N := by omega
  have htwoM : 2 * (D * N) + 1 ≤ E * N := by
    rw [show E * N = 2 * (D * N) + N by dsimp [E]; ring]
    omega
  have hfour' : hwFourTermCount N (D * N) ≤ C₀ * D ^ 3 * N ^ 6 := by
    calc
      hwFourTermCount N (D * N) ≤ C₀ * (N * (D * N)) ^ 3 :=
        hfour N (D * N) hN hNM
      _ = C₀ * D ^ 3 * N ^ 6 := by ring
  have hquartic : (2 * (D * N) + 1) ^ 4 ≤ E ^ 4 * N ^ 6 := by
    calc
      (2 * (D * N) + 1) ^ 4 ≤ (E * N) ^ 4 := Nat.pow_le_pow_left htwoM 4
      _ = E ^ 4 * N ^ 4 := by ring
      _ ≤ E ^ 4 * N ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (by omega))
  have hcubic : 4 * (2 * N + 1) ^ 3 * (2 * (D * N) + 1) ^ 3 ≤
      108 * E ^ 3 * N ^ 6 := by
    calc
      4 * (2 * N + 1) ^ 3 * (2 * (D * N) + 1) ^ 3 ≤
          4 * (3 * N) ^ 3 * (E * N) ^ 3 := by
        gcongr
      _ = 108 * E ^ 3 * N ^ 6 := by ring
  have hcenter := hw_centeredFourTerm_card_le N (D * N)
  have hcenter' : #(hwCenteredFourTerm N (D * N)) ≤ C * N ^ 6 := by
    calc
      #(hwCenteredFourTerm N (D * N)) ≤
          hwFourTermCount N (D * N) + (2 * (D * N) + 1) ^ 4 +
            4 * (2 * N + 1) ^ 3 * (2 * (D * N) + 1) ^ 3 := hcenter
      _ ≤ C₀ * D ^ 3 * N ^ 6 + E ^ 4 * N ^ 6 + 108 * E ^ 3 * N ^ 6 :=
        Nat.add_le_add (Nat.add_le_add hfour' hquartic) hcubic
      _ = C * N ^ 6 := by dsimp [C]; ring
  calc
    #(hwMomentFinset 4 N (hwPolyEval 2 a)) ≤
        #(hwCenteredFourTerm N (3 * c * N)) :=
      hw_quadratic_moment_le_centered c N a ha ha₂
    _ = #(hwCenteredFourTerm N (D * N)) := by rfl
    _ ≤ C * N ^ 6 := hcenter'

end MathlibExt.NumberTheory.HilbertWaringWanted
