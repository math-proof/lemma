import Instance.Data.Fin.Arithmetic
import Lemma.Matrix.Lt0Sum.is.LtToNat_Min_AddAdd
open Matrix


/--
If the dilation divides the lower reach, every row of the square dilated band of the
all-ones matrix has a positive sum.
-/
@[path]
private lemma main
  [AddCommMonoidWithOne α]
  [PartialOrder α]
  [ZeroLEOneClass α]
  [IsOrderedCancelAddMonoid α]
  [NeZero (1 : α)]
  [NeZero n]
  [NeZero (d : ℕ)]
  {l u : ℕ}
-- given
  (h_dl : (d : ℤ) ∣ (l : ℤ)) :
-- imply
  0 < ((𝟙[n, n] : α ^ [n, n]).band_part l u d)ᵀ.sum := by
-- proof
  intro i
  have hsum : (((𝟙[n, n] : α ^ [n, n]).band_part l u d)ᵀ.sum) i =
      ((𝟙[n, n] : α ^ [n, n]).band_part l u d i).sum := by
    unfold Function.sum
    have hfin : (∑ᶠ a : Fin n, ((𝟙[n, n] : α ^ [n, n]).band_part l u d)ᵀ a) =
        ∑ a : Fin n, ((𝟙[n, n] : α ^ [n, n]).band_part l u d)ᵀ a :=
      finsum_eq_sum_of_fintype _
    rw [hfin]
    erw [Finset.sum_apply]
    rw [finsum_eq_sum_of_fintype]
    simp only [Matrix.transpose_apply]
  rw [hsum]
  apply Lt0Sum.of.LtToNat_Min_AddAdd (i := i)
  let a : ℤ := (i : ℤ) - l
  have hmod_le : (i : ℤ) % (d : ℤ) ≤ (i : ℤ) := by
    have hdiv : 0 ≤ (i : ℤ) / (d : ℤ) :=
      Int.ediv_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have heq : (i : ℤ) / (d : ℤ) * (d : ℤ) + (i : ℤ) % (d : ℤ) = (i : ℤ) :=
      Int.ediv_mul_add_emod (i : ℤ) (d : ℤ)
    have hmul : 0 ≤ (i : ℤ) / (d : ℤ) * (d : ℤ) :=
      mul_nonneg hdiv (Int.natCast_nonneg _)
    linarith
  have hres : a % (d : ℤ) = (i : ℤ) % (d : ℤ) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    have : a - (i : ℤ) = -(l : ℤ) := by
      simp only [a]
      ring
    rw [this]
    exact dvd_neg.mpr h_dl
  have hnn : 0 ≤ a ⊔ a % (d : ℤ) :=
    (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne d)).trans (le_max_right _ _)
  have hle : ((a ⊔ a % (d : ℤ)).toNat : ℤ) ≤ (i : ℤ) := by
    rw [Int.toNat_of_nonneg hnn, hres]
    exact max_le (by simp only [a]; omega) hmod_le
  have hnat : (a ⊔ a % (d : ℤ)).toNat ≤ (i : ℕ) := by
    exact_mod_cast hle
  simp only [a] at hnat
  refine Nat.lt_min.mpr ⟨?_, ?_⟩
  ·
    exact lt_of_le_of_lt hnat i.isLt
  ·
    exact lt_of_le_of_lt hnat (by omega)


-- created on 2026-12-09
