module
import all Def.Combinatorics.Enumerative.Stirling
import all Abbrev.Combinatorics.Enumerative.ZagierCyclicPermutationProduct
import all Abbrev.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part3
import all Abbrev.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part7
import all Def.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part42
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.GroupTheory.Perm.Fin
public import Def.Combinatorics.Enumerative.Stirling.Part4
public import Lemma.Finset.Enumerative.Stirling
public import Def.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part42


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/ZagierCyclicPermutationProduct.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/
/-!
# Products of two cyclic permutations

This file proves Zagier's formula for the cycle-count distribution of the product of two
cyclic permutations. It also identifies unsigned Stirling numbers of the first kind with
permutations having a prescribed number of cycles, counting fixed points as cycles.
-/
namespace MetaMathlibExt
private theorem zagCard_fullCycles (n : ℕ) (hn : 0 < n) :
  Fintype.card {σ : Equiv.Perm (Fin n) //
    Multiset.card σ.cycleType + Fintype.card (Function.fixedPoints σ) = 1} =
    (n - 1).factorial := by
  rw [card_perm_cycleCount_eq_stirlingFirst]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa using Nat.stirlingFirst_one_right m

private theorem zag_card_cycleMinima {n : ℕ}
  (e π : Equiv.Perm (Fin n)) :
  (zagCycleMinima e π).card = cycleQuotientCount π := by
  rw [cycleQuotientCount,
    Nat.card_congr (zagCycleQuotientEquivMinima e π),
    Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem zagCard_oddMarks_depth {n : ℕ}
  (e π : Equiv.Perm (Fin n)) (d : ℕ) :
  Nat.card {q : Σ root, ZagOddMarks e π root // q.2.depth = d} =
    (cycleQuotientCount π).choose (2 * d + 3) := by
  rw [Nat.card_congr (zagOddMarksDepthEquivPowerset e π d),
    Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard, zag_card_cycleMinima]

private theorem zagCard_planeConfigDiagonal
  (n k : ℕ) (hn : 0 < n) :
  Nat.card (ZagPlaneConfigDiagonal n hn k) =
    (n - 1).factorial * Nat.stirlingFirst n k := by
  rw [Nat.card_congr (zagPlaneConfigDiagonalEquivProduct n k hn), Nat.card_prod]
  have horder : Nat.card (ZagAnchoredOrder n hn) = (n - 1).factorial := by
    rw [Nat.card_congr (zagAnchoredOrderEquivFullCycle n hn),
      Nat.card_eq_fintype_card]
    simpa only [cycleQuotientCount_eq] using zagCard_fullCycles n hn
  have hcycles :
    Fintype.card {D : Equiv.Perm (Fin n) // cycleQuotientCount D = k} =
      Nat.stirlingFirst n k := by
    simpa only [cycleQuotientCount_eq] using card_perm_cycleCount_eq_stirlingFirst n k
  rw [horder, Nat.card_eq_fintype_card, hcycles]

private theorem zagCard_planeConfigDiagonal_decompose
  (n k : ℕ) (hn : 0 < n) (hparity : Even (n - k)) :
  Nat.card (ZagPlaneConfigDiagonal n hn k) =
    Nat.card (ZagPlaneConfigBy n hn 1 k) +
      ∑ d : Fin n, Nat.card (ZagPlaneConfigBy n hn (2 * d.val + 3) k) := by
  let E := zagOddVerticalDecompositionEquiv n k hn hparity
  rw [← Nat.card_congr E, Nat.card_sum, Nat.card_sigma]
  have hcard (j : ℕ) :
    Nat.card (ZagVerticalFiber n hn k j) =
      Nat.card (ZagPlaneConfigBy n hn j k) :=
    (Nat.card_congr (zagPlaneConfigByEquivVerticalFiber n hn j k)).symm
  rw [hcard]
  simp_rw [hcard]

private theorem zagCard_originalTotal_eq_sum_depth
  (n k l : ℕ) (hn : 0 < n) :
  Nat.card (ZagOriginalTotal n hn k l) =
    ∑ d : Fin n,
      (k + 2 * (d.val + 1)).choose (2 * d.val + 3) *
        Nat.card (ZagPlaneConfigBy n hn (k + 2 * (d.val + 1)) l) := by
  classical
  let E := (zagOriginalTotalEquivPointedConfigBy n hn k l).trans
    ((zagPointedConfigByEquivOddMarkedConfigBy n hn k l).trans
      (zagOddMarkedConfigByEquivDepthDecomposition n hn k l))
  rw [Nat.card_congr E, Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.card_sigma]
  have hmarks (q : ZagPlaneConfigBy n hn (k + 2 * (d.val + 1)) l) :
    Nat.card {m : Σ root, ZagOddMarks q.1.1.1 q.1.2 root //
      m.2.depth = d.val} =
      (k + 2 * (d.val + 1)).choose (2 * d.val + 3) := by
    rw [zagCard_oddMarks_depth, q.2.1]
  simp_rw [hmarks]
  rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
    Nat.card_eq_fintype_card, Nat.mul_comm]

private theorem zagCard_reflectedTotal_eq_sum_depth
  (n k : ℕ) (hn : 0 < n) :
  Nat.card (ZagReflectedTotal n hn k) =
    ∑ d : Fin n,
      Nat.card (ZagPlaneConfigBy n hn (2 * d.val + 3) k) := by
  rw [Nat.card_congr (zagReflectedTotalEquivOriginalTotal n k hn),
    zagCard_originalTotal_eq_sum_depth]
  apply Finset.sum_congr rfl
  intro d hd
  have hindex : 1 + 2 * (d.val + 1) = 2 * d.val + 3 := by omega
  rw [hindex, Nat.choose_self, one_mul]


theorem zagPlaneConfig_recurrence
    (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n)
    (hparity : Even (n - k)) :
    (n + 1 - k) * Nat.card (ZagPlaneConfig n hn k) =
      (∑ d : Fin n,
        (k + 2 * (d.val + 1)).choose (k - 1) *
          Nat.card (ZagPlaneConfig n hn (k + 2 * (d.val + 1)))) +
        (n - 1).factorial * Nat.stirlingFirst n k := by
  have hpair := zagCard_originalTotal_add_reflectedTotal n k hn
  have horiginal := zagCard_originalTotal_eq_sum_depth n k 1 hn
  have hreflected := zagCard_reflectedTotal_eq_sum_depth n k hn
  have hdecompose := zagCard_planeConfigDiagonal_decompose n k hn hparity
  have htotal := zagCard_planeConfigDiagonal n k hn
  have hswap : Nat.card (ZagPlaneConfig n hn k) =
      Nat.card (ZagPlaneConfigBy n hn 1 k) :=
    Nat.card_congr (zagReflectConfigEquiv n hn k 1)
  have hreflected_add :
      Nat.card (ZagReflectedTotal n hn k) +
          Nat.card (ZagPlaneConfig n hn k) =
        (n - 1).factorial * Nat.stirlingFirst n k := by
    calc
      _ = (∑ d : Fin n,
            Nat.card (ZagPlaneConfigBy n hn (2 * d.val + 3) k)) +
          Nat.card (ZagPlaneConfig n hn k) := by rw [hreflected]
      _ = Nat.card (ZagPlaneConfigBy n hn 1 k) +
          ∑ d : Fin n,
            Nat.card (ZagPlaneConfigBy n hn (2 * d.val + 3) k) := by
        rw [← hswap]
        exact Nat.add_comm _ _
      _ = Nat.card (ZagPlaneConfigDiagonal n hn k) := hdecompose.symm
      _ = (n - 1).factorial * Nat.stirlingFirst n k := htotal
  have hchoose (d : Fin n) :
      (k + 2 * (d.val + 1)).choose (2 * d.val + 3) =
        (k + 2 * (d.val + 1)).choose (k - 1) := by
    have hsum : k + 2 * (d.val + 1) =
        (2 * d.val + 3) + (k - 1) := by omega
    calc
      _ = ((2 * d.val + 3) + (k - 1)).choose (2 * d.val + 3) := by rw [hsum]
      _ = ((2 * d.val + 3) + (k - 1)).choose (k - 1) := Nat.choose_symm_add
      _ = (k + 2 * (d.val + 1)).choose (k - 1) := by rw [hsum]
  simp_rw [hchoose] at horiginal
  have hcoefficient : n + 1 - k = (n - k) + 1 := by omega
  calc
    (n + 1 - k) * Nat.card (ZagPlaneConfig n hn k) =
        (n - k) * Nat.card (ZagPlaneConfig n hn k) +
          Nat.card (ZagPlaneConfig n hn k) := by
      rw [hcoefficient, add_mul, one_mul]
    _ = (Nat.card (ZagOriginalTotal n hn k 1) +
          Nat.card (ZagReflectedTotal n hn k)) +
        Nat.card (ZagPlaneConfig n hn k) := by rw [hpair]
    _ = Nat.card (ZagOriginalTotal n hn k 1) +
        (Nat.card (ZagReflectedTotal n hn k) +
          Nat.card (ZagPlaneConfig n hn k)) := Nat.add_assoc _ _ _
    _ = Nat.card (ZagOriginalTotal n hn k 1) +
        (n - 1).factorial * Nat.stirlingFirst n k := by rw [hreflected_add]
    _ = (∑ d : Fin n,
          (k + 2 * (d.val + 1)).choose (k - 1) *
            Nat.card (ZagPlaneConfig n hn (k + 2 * (d.val + 1)))) +
        (n - 1).factorial * Nat.stirlingFirst n k := by rw [horiginal]

end MetaMathlibExt
