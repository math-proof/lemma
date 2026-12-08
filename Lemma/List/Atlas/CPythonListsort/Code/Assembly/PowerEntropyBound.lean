import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.CPythonListsort.Code.Assembly.PowerEntropyBound
import Lemma.List.Atlas.CPythonListsort.Code.Equivalence.PowerloopResults
open CPythonListsort


namespace CPythonListsort

/--
[powerScaledQuotient_mod_two](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/PowerEntropyBound.lean)
-/
@[path]
lemma powerScaledQuotient_mod_two
  {x n k : Nat} :
-- imply
  powerScaledQuotient x n k % 2 = powerloopQuotientBit x n k := by
-- proof
  rfl

end CPythonListsort

namespace CPythonListsort

/--
[powerScaledQuotient_succ_div_two](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/PowerEntropyBound.lean)
-/
@[path]
lemma powerScaledQuotient_succ_div_two
  {x n k : Nat} :
-- imply
  powerScaledQuotient x n (k + 1) / 2 = powerScaledQuotient x n k := by
-- proof
  unfold powerScaledQuotient
  rw [Nat.div_div_eq_div_mul, pow_succ]
  have htwo : 0 < (2 : Nat) := by omega
  calc
    2 ^ k * 2 * x / (n * 2) =
      2 * (2 ^ k * x) / (2 * n) := by
      congr 1 <;> ring
    _ = 2 ^ k * x / n := Nat.mul_div_mul_left (2 ^ k * x) n htwo

end CPythonListsort

namespace CPythonListsort

/--
[powerScaledQuotient_eq_of_bits_eq_up_to](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/PowerEntropyBound.lean)
-/
@[path]
lemma powerScaledQuotient_eq_of_bits_eq_up_to
  {x y n k : Nat}
-- given
  (hx : x < 2 * n)
  (hy : y < 2 * n)
  (hbits : ∀ j ≤ k, powerloopQuotientBit x n j = powerloopQuotientBit y n j) :
-- imply
  powerScaledQuotient x n k = powerScaledQuotient y n k := by
-- proof
  induction k with
  | zero =>
    have hn : 0 < n := by omega
    have hxq : powerScaledQuotient x n 0 < 2 := by
      simpa [powerScaledQuotient] using
        (Nat.div_lt_iff_lt_mul hn).2 hx
    have hyq : powerScaledQuotient y n 0 < 2 := by
      simpa [powerScaledQuotient] using
        (Nat.div_lt_iff_lt_mul hn).2 hy
    have hmod :
      powerScaledQuotient x n 0 % 2 =
        powerScaledQuotient y n 0 % 2 := by
      rw [powerScaledQuotient_mod_two,
        powerScaledQuotient_mod_two]
      exact hbits 0 (by omega)
    rwa [Nat.mod_eq_of_lt hxq, Nat.mod_eq_of_lt hyq] at hmod
  | succ k ih =>
    have hprior : ∀ j ≤ k,
      powerloopQuotientBit x n j =
        powerloopQuotientBit y n j := by
      intro j hj
      exact hbits j (by omega)
    have hdiv :
      powerScaledQuotient x n (k + 1) / 2 =
        powerScaledQuotient y n (k + 1) / 2 := by
      rw [powerScaledQuotient_succ_div_two,
        powerScaledQuotient_succ_div_two]
      exact ih hprior
    have hmod :
      powerScaledQuotient x n (k + 1) % 2 =
        powerScaledQuotient y n (k + 1) % 2 := by
      rw [powerScaledQuotient_mod_two,
        powerScaledQuotient_mod_two]
      exact hbits (k + 1) (by omega)
    have hxsplit :=
      Nat.mod_add_div (powerScaledQuotient x n (k + 1)) 2
    have hysplit :=
      Nat.mod_add_div (powerScaledQuotient y n (k + 1)) 2
    omega

end CPythonListsort

namespace CPythonListsort

/--
[gap_pow_lt_of_firstDifferingQuotientBit](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/PowerEntropyBound.lean)
-/
@[path]
lemma gap_pow_lt_of_firstDifferingQuotientBit
  {a b n k : Nat}
-- given
  (ha : a < b)
  (hb : b < 2 * n)
  (hk : IsFirstDifferingQuotientBit a b n k)
  (hkpos : 0 < k) :
-- imply
  2 ^ (k - 1) * (b - a) < n := by
-- proof
  have hn : 0 < n := by omega
  have haBound : a < 2 * n := by omega
  have hbits : ∀ j ≤ k - 1,
    powerloopQuotientBit a n j = powerloopQuotientBit b n j := by
    intro j hj
    exact hk.2.2 j (by omega)
  have hquot := powerScaledQuotient_eq_of_bits_eq_up_to
    haBound hb hbits
  let scale := 2 ^ (k - 1)
  have hscale : 0 < scale := by positivity
  have hscaledLt : scale * a < scale * b :=
    Nat.mul_lt_mul_of_pos_left ha hscale
  have haDecompose := Nat.div_add_mod (scale * a) n
  have hbDecompose := Nat.div_add_mod (scale * b) n
  have haMod : (scale * a) % n < n := Nat.mod_lt _ hn
  have hbMod : (scale * b) % n < n := Nat.mod_lt _ hn
  change scale * a / n = scale * b / n at hquot
  let quotient := scale * a / n
  have haQuotient : scale * a / n = quotient := rfl
  have hbQuotient : scale * b / n = quotient := hquot.symm
  rw [haQuotient] at haDecompose
  rw [hbQuotient] at hbDecompose
  have hscaledGap : scale * (b - a) = scale * b - scale * a := by
    exact Nat.mul_sub_left_distrib scale b a
  have hsub :
    scale * b - scale * a =
      (scale * b) % n - (scale * a) % n := by
    omega
  rw [hscaledGap, hsub]
  omega

end CPythonListsort

namespace CPythonListsort

/--
[firstDifferingPower_lt_logb_gap_add_two](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/PowerEntropyBound.lean)
-/
@[path]
lemma firstDifferingPower_lt_logb_gap_add_two
  {a b n k leafLength : Nat}
-- given
  (ha : a < b)
  (hb : b < 2 * n)
  (hk : IsFirstDifferingQuotientBit a b n k)
  (hleaf : 0 < leafLength)
  (hleafN : leafLength ≤ n)
  (hleafGap : leafLength ≤ b - a) :
-- imply
  ((k + 1 : Nat) : Real) < Real.logb 2 ((n : Real) / (leafLength : Real)) + 2 := by
-- proof
  have hn : 0 < n := by omega
  have hnReal : (0 : Real) < n := by exact_mod_cast hn
  have hleafReal : (0 : Real) < leafLength := by exact_mod_cast hleaf
  by_cases hkzero : k = 0
  · subst k
    have hratio : (1 : Real) ≤ (n : Real) / (leafLength : Real) := by
      apply (le_div_iff₀ hleafReal).2
      simpa using (show (leafLength : Real) ≤ n by exact_mod_cast hleafN)
    have hlog : 0 ≤ Real.logb 2 ((n : Real) / (leafLength : Real)) :=
      Real.logb_nonneg (by norm_num) hratio
    norm_num
    linarith
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hkzero
    have hgap := gap_pow_lt_of_firstDifferingQuotientBit ha hb hk hkpos
    have hpowLeaf : 2 ^ (k - 1) * leafLength < n := by
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hleafGap) hgap
    have hratioPos : (0 : Real) < (n : Real) / (leafLength : Real) :=
      div_pos hnReal hleafReal
    have hrpow :
      (2 : Real) ^ ((k - 1 : Nat) : Real) <
        (n : Real) / (leafLength : Real) := by
      rw [Real.rpow_natCast]
      apply (lt_div_iff₀ hleafReal).2
      exact_mod_cast hpowLeaf
    have hlog :
      ((k - 1 : Nat) : Real) <
        Real.logb 2 ((n : Real) / (leafLength : Real)) :=
      (Real.lt_logb_iff_rpow_lt (by norm_num) hratioPos).2 hrpow
    have hkCast : ((k : Nat) : Real) = ((k - 1 : Nat) : Real) + 1 := by
      have hkNat : k = (k - 1) + 1 := by omega
      exact_mod_cast hkNat
    push_cast
    rw [hkCast]
    linarith

end CPythonListsort

namespace CPythonListsort

/--
[powerloop_lt_logb_component_add_two](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/PowerEntropyBound.lean)
-/
@[path]
lemma powerloop_lt_logb_component_add_two
  {s1 n1 n2 n : PySSize}
  {leafLength : Nat}
-- given
  (hvalid : ValidPowerloopInput s1 n1 n2 n)
  (hleaf : 0 < leafLength)
  (hleafGap : leafLength ≤ n1.toNat + n2.toNat) :
-- imply
  (powerloop s1 n1 n2 n : Real) < Real.logb 2 ((n.toNat : Real) / (leafLength : Real)) + 2 := by
-- proof
  have hresult :=
    List.Atlas.CPythonListsort.Code.Equivalence.PowerloopResults.powerloopResult
      s1 n1 n2 n hvalid
  dsimp only at hresult
  obtain ⟨_, k, _, hpower, hk⟩ := hresult
  have hbounds :=
    List.Atlas.CPythonListsort.Code.Equivalence.PowerloopResults s1 n1 n2 n hvalid
  dsimp only at hbounds
  obtain ⟨_, hab, hb, _, _, _, _⟩ := hbounds
  have hgap :
    (2 * s1.toNat + n1.toNat + n1.toNat + n2.toNat) -
      (2 * s1.toNat + n1.toNat) =
      n1.toNat + n2.toNat := by
    omega
  rw [hpower]
  have hleafN : leafLength ≤ n.toNat := by
    have hsum := hvalid.2.2.2.2.2.2.1
    omega
  apply firstDifferingPower_lt_logb_gap_add_two hab hb hk hleaf hleafN
  rwa [hgap]

end CPythonListsort


-- created on 2026-10-23
