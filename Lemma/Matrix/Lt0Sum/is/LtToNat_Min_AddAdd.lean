import Def.Function.Type
import Lemma.Matrix.Lt0Sum.is.LeCeil_FloorDivSubMin_Add
import Lemma.Rat.LeCeil_Floor.is.Any_And_Dvd_AddSub
open Matrix Rat Set


/--
attribute generated:
- [path](?lemma=Matrix.Lt0Sum.is.LtToNat_Min_AddAdd)
- [mp](?lemma=Matrix.LtToNat_Min_AddAdd.of.Lt0Sum)
- [mpr](?lemma=Matrix.Lt0Sum.of.LtToNat_Min_AddAdd)
-/
@[path, mp, mpr]
private lemma main
  [AddCommMonoidWithOne α]
  [PartialOrder α]
  [ZeroLEOneClass α]
  [IsOrderedCancelAddMonoid α]
  [NeZero (1 : α)]
  [NeZero n]
  [NeZero (d : ℕ)]
  {m l u : ℕ}
  {i : Fin m} :
-- imply
  0 < ((𝟙[m, n] : α ^ (m × n)).band_part l u d i).sum ↔
    (((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d).toNat < n ⊓ ((i : ℕ) + u + 1) := by
-- proof
  apply Iff.trans Lt0Sum.is.LeCeil_FloorDivSubMin_Add
  let a : ℤ := (i : ℤ) - l
  let β : ℕ := (a ⊔ a % (d : ℤ)).toNat
  have hnn : 0 ≤ a ⊔ a % (d : ℤ) :=
    (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne d)).trans (le_max_right _ _)
  have hβ : (β : ℤ) = a ⊔ a % (d : ℤ) := by
    simpa [β] using Int.toNat_of_nonneg hnn
  have hstop : (n - 1) ⊓ ((i : ℕ) + u) + 1 = n ⊓ ((i : ℕ) + u + 1) := by
    have := NeZero.pos n
    omega
  constructor
  ·
    intro hceil
    obtain ⟨j, hband, hdvd⟩ := Any_And_Dvd_AddSub.of.LeCeil_Floor (l := l) (u := u) (i := ↑i) hceil
    rw [Set.mem_Icc] at hband
    have hja : a ≤ (j : ℤ) := by
      simp only [a]
      linarith [hband.1]
    have hju : (j : ℤ) ≤ (i : ℤ) + u := by linarith [hband.2]
    have hsub : (j : ℤ) - a = (j : ℤ) - (i : ℤ) + l := by
      simp only [a]
      ring
    have hmod : (j : ℤ) % (d : ℤ) = a % (d : ℤ) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd (by rwa [hsub]))
    have hrj : a % (d : ℤ) ≤ (j : ℤ) := by
      have hdiv : 0 ≤ (j : ℤ) / (d : ℤ) :=
        Int.ediv_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      have heq : (j : ℤ) / (d : ℤ) * (d : ℤ) + a % (d : ℤ) = (j : ℤ) := by
        rw [← hmod]
        exact Int.ediv_mul_add_emod (j : ℤ) (d : ℤ)
      have hmul : 0 ≤ (j : ℤ) / (d : ℤ) * (d : ℤ) :=
        mul_nonneg hdiv (Int.natCast_nonneg _)
      linarith
    have hβj : (β : ℤ) ≤ (j : ℤ) := by
      rw [hβ]
      exact max_le hja hrj
    have hjmin : (j : ℕ) ≤ (n - 1) ⊓ ((i : ℕ) + u) :=
      Nat.le_min.mpr ⟨Nat.le_pred_of_lt j.isLt, by exact_mod_cast hju⟩
    have hβmin : β ≤ (n - 1) ⊓ ((i : ℕ) + u) :=
      le_trans (by exact_mod_cast hβj) hjmin
    rw [← hstop]
    exact Nat.lt_succ_of_le hβmin
  ·
    intro hlt
    let j : Fin n := ⟨β, lt_of_lt_of_le hlt (Nat.min_le_left _ _)⟩
    have hjz : (j : ℤ) = (β : ℤ) := by simp [j]
    refine LeCeil_Floor.of.Any_And_Dvd_AddSub (l := l) (u := u) (i := ↑i) ⟨j, ?_, ?_⟩
    ·
      rw [Set.mem_Icc, hjz]
      constructor
      ·
        rw [hβ]
        have : a ≤ a ⊔ a % (d : ℤ) := le_max_left _ _
        simp only [a] at this
        linarith
      ·
        have hβu : β ≤ (i : ℕ) + u := by
          have : β < (i : ℕ) + u + 1 := lt_of_lt_of_le hlt (Nat.min_le_right _ _)
          omega
        have : (β : ℤ) ≤ (i : ℤ) + u := by exact_mod_cast hβu
        linarith
    ·
      rw [hjz, show (β : ℤ) - (i : ℤ) + l = (β : ℤ) - a by simp only [a]; ring, hβ]
      obtain h | h := le_total (a % (d : ℤ)) a
      ·
        rw [max_eq_left h, sub_self]
        exact dvd_zero _
      ·
        simpa [max_eq_right h] using Int.dvd_emod_sub_self


-- created on 2026-12-09
