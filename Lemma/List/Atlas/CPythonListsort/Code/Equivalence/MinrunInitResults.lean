module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Structure.CPythonListsort.Code.Equivalence.MinrunResults
public import Def.CPythonListsort.Code.Equivalence.Minrun.Part2
public import Lemma.List.Atlas.CPythonListsort.Code.Equivalence.Minrun
public import Theorem.CPythonListsort.Code.Equivalence.PowerloopResults
public section
open CPythonListsort


namespace CPythonListsort

/--
[minrunExponentSpecLoop_characterization](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Equivalence/MinrunResults.lean)
-/
lemma minrunExponentSpecLoop_characterization
  {fuel listSize exponent : Nat}
-- given
  (hwitness : ∃ d < fuel, listSize / 2 ^ (exponent + d) < 64) :
-- imply
  let out := minrunExponentSpecLoop fuel listSize exponent; out.2 = true ∧ out.1 < exponent + fuel ∧ listSize / 2 ^ out.1 < 64 ∧ ∀ j, exponent ≤ j → j < out.1 → 64 ≤ listSize / 2 ^ j := by
-- proof
  induction fuel generalizing exponent with
  | zero =>
    obtain ⟨d, hd, _⟩ := hwitness
    omega
  | succ fuel ih =>
    simp only [minrunExponentSpecLoop]
    by_cases hcurrent : listSize >>> exponent < 64
    · rw [ite_eq_left hcurrent]
      constructor
      · rfl
      constructor
      · omega
      constructor
      · simpa [Nat.shiftRight_eq_div_pow] using hcurrent
      · intro j _ hj
        omega
    · rw [ite_eq_right hcurrent]
      have hcurrentDiv : 64 ≤ listSize / 2 ^ exponent := by
        rw [Nat.shiftRight_eq_div_pow] at hcurrent
        omega
      obtain ⟨d, hdFuel, hd⟩ := hwitness
      have hdPos : 0 < d := by
        by_contra hnot
        have hdZero : d = 0 := by omega
        subst d
        simp only [Nat.add_zero] at hd
        omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      have htailWitness : ∃ d' < fuel,
        listSize / 2 ^ (exponent + 1 + d') < 64 := by
        refine ⟨d, by omega, ?_⟩
        have heq : exponent + d.succ = exponent + 1 + d := by omega
        rwa [heq] at hd
      have htail := ih (exponent := exponent + 1) htailWitness
      obtain ⟨hstopped, hbound, hsuccess, hleast⟩ := htail
      refine ⟨hstopped, ?_, hsuccess, ?_⟩
      · omega
      · intro j hjLower hjUpper
        by_cases hj : j = exponent
        · subst j
          exact hcurrentDiv
        · exact hleast j (by omega) hjUpper

end CPythonListsort

namespace CPythonListsort

/--
[minrunExponentCharacterization](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Equivalence/MinrunResults.lean)
-/
lemma minrunExponentCharacterization
  {listSize : PySSize}
-- given
  (_hlistSize : listSize.Nonnegative)
  (hmax : listSize.toNat ≤ PY_LIST_MAX) :
-- imply
  let out := minrunExponentSpecLoop 64 listSize.toNat 0; out.2 = true ∧ out.1 < 64 ∧ listSize.toNat / 2 ^ out.1 < 64 ∧ ∀ j < out.1, 64 ≤ listSize.toNat / 2 ^ j := by
-- proof
  have hwitness : ∃ d < 64, listSize.toNat / 2 ^ (0 + d) < 64 := by
    refine ⟨63, by omega, ?_⟩
    have hlt : listSize.toNat < 2 ^ 63 := by
      rw [pyListMax_eq] at hmax
      norm_num at hmax ⊢
      omega
    rw [Nat.zero_add, Nat.div_eq_of_lt hlt]
    omega
  have hspec := minrunExponentSpecLoop_characterization (fuel := 64) (listSize := listSize.toNat) (exponent := 0) hwitness
  simpa using hspec

end CPythonListsort

namespace CPythonListsort

/--
[minrunExponent_lt_64](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Equivalence/MinrunResults.lean)
-/
lemma minrunExponent_lt_64
  {listSize : PySSize}
-- given
  (hlistSize : listSize.Nonnegative)
  (hmax : listSize.toNat ≤ PY_LIST_MAX) :
-- imply
  (minrunExponentSpecLoop 64 listSize.toNat 0).1 < 64 :=
-- proof
  (minrunExponentCharacterization (listSize := listSize) hlistSize hmax).2.1

end CPythonListsort

namespace CPythonListsort

/--
[minrunInit_stops_and_exponent_lt_64](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Equivalence/MinrunResults.lean)
-/
lemma minrunInit_stops_and_exponent_lt_64
  {listSize : PySSize}
-- given
  (hlistSize : listSize.Nonnegative)
  (hmax : listSize.toNat ≤ PY_LIST_MAX) :
-- imply
  (minrunInitTraced listSize).stopped = true ∧ (minrunInit listSize).mr_e.toNat < 64 := by
-- proof
  have hinit := minrunInit_exponent_eq_spec (listSize := listSize) hlistSize
  have hcharacterization := minrunExponentCharacterization (listSize := listSize) hlistSize hmax
  dsimp only at hinit hcharacterization ⊢
  exact ⟨hinit.2.2.trans hcharacterization.1, hinit.1.trans_lt hcharacterization.2.1⟩

end CPythonListsort

namespace CPythonListsort

/--
[minrunExponent_le_60](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Equivalence/MinrunResults.lean)
-/
lemma minrunExponent_le_60
  {listSize : PySSize}
-- given
  (hlistSize : listSize.Nonnegative)
  (hmax : listSize.toNat ≤ PY_LIST_MAX) :
-- imply
  (minrunExponentSpecLoop 64 listSize.toNat 0).1 ≤ 60 := by
-- proof
  have hcharacterization := minrunExponentCharacterization (listSize := listSize) hlistSize hmax
  dsimp only at hcharacterization
  by_contra hnot
  have hleast := hcharacterization.2.2.2 60 (by omega)
  have hlt : listSize.toNat < 2 ^ 60 := by
    rw [pyListMax_eq] at hmax
    norm_num at hmax ⊢
    omega
  rw [Nat.div_eq_of_lt hlt] at hleast
  omega

end CPythonListsort

namespace CPythonListsort

/--
[minrunInit_modulus_le_listSize](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Equivalence/MinrunResults.lean)
-/
lemma minrunInit_modulus_le_listSize
  {listSize : PySSize}
-- given
  (hNonnegative : listSize.Nonnegative)
  (hMax : listSize.toNat ≤ PY_LIST_MAX)
  (hPositive : 0 < listSize.toNat) :
-- imply
  2 ^ (minrunInit listSize).mr_e.toNat ≤ listSize.toNat := by
-- proof
  let out := minrunExponentSpecLoop 64 listSize.toNat 0
  have hinit := minrunInit_exponent_eq_spec (listSize := listSize) hNonnegative
  have hcharacterization :=
    minrunExponentCharacterization (listSize := listSize) hNonnegative hMax
  change 2 ^ (minrunInit listSize).mr_e.toNat ≤ listSize.toNat
  rw [hinit.1]
  by_cases hzero : out.1 = 0
  · rw [hzero]
    exact hPositive
  · obtain ⟨exponent, hexponent⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    change 2 ^ out.1 ≤ listSize.toNat
    dsimp only at hcharacterization
    rw [hexponent] at hcharacterization ⊢
    have hprevious :
      64 ≤ listSize.toNat / 2 ^ exponent := by
      exact hcharacterization.2.2.2 exponent (by omega)
    have hpowPositive : 0 < 2 ^ exponent := by positivity
    have hscaled : 64 * 2 ^ exponent ≤ listSize.toNat :=
      (Nat.le_div_iff_mul_le hpowPositive).mp hprevious
    rw [pow_succ]
    omega

end CPythonListsort

namespace CPythonListsort

/--
[minrunInit_mask_lt_modulus](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Equivalence/MinrunResults.lean)
-/
lemma minrunInit_mask_lt_modulus
  {listSize : PySSize}
-- given
  (hNonnegative : listSize.Nonnegative)
  (hMax : listSize.toNat ≤ PY_LIST_MAX) :
-- imply
  (minrunInit listSize).mr_mask.toNat < 2 ^ (minrunInit listSize).mr_e.toNat := by
-- proof
  simp only [minrunInit, minrunInitTraced]
  rw [minrunExponentLoop_eq_spec (fuel := 64) (listSize := listSize) (exponent := 0) hNonnegative]
  have hbound := minrunExponent_lt_64 (listSize := listSize) hNonnegative hMax
  have hlt : (minrunExponentSpecLoop 64 listSize.toNat 0).1 < 2 ^ 64 := by
    norm_num at hbound ⊢
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  apply cIntMinrunMask_toNat_lt_pow

end CPythonListsort

namespace CPythonListsort

/--
[minrunInit_rangeInv](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Equivalence/MinrunResults.lean)
-/
lemma minrunInit_rangeInv
  (listSize : PySSize) (hNonnegative : listSize.Nonnegative)
  (hMax : listSize.toNat ≤ PY_LIST_MAX) (hPositive : 0 < listSize.toNat) :
  MinrunRangeInv (minrunInit listSize) := by
  have hinit := minrunInit_exponent_eq_spec (listSize := listSize) hNonnegative
  have hcharacterization :=
    minrunExponentCharacterization (listSize := listSize) hNonnegative hMax
  constructor
  · simpa [minrunInit, minrunInitTraced] using hMax
  · rw [hinit.1]
    exact minrunExponent_le_60 (listSize := listSize) hNonnegative hMax
  · rw [hinit.2.1]
    simp
  · exact minrunInit_mask_lt_modulus (listSize := listSize) hNonnegative hMax
  · exact minrunInit_modulus_le_listSize (listSize := listSize) hNonnegative hMax hPositive
  · rw [hinit.1]
    exact hcharacterization.2.2.1

end CPythonListsort
