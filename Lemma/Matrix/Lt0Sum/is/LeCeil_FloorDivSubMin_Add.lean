import Def.Function.Type
import Lemma.Matrix.BandPartGet1.eq.Stack_ToNatAnd_Dvd_AddSub
import Lemma.Rat.LeCeil_Floor.is.Any_And_Dvd_AddSub
import Syntax.LinearAlgebra.Matrix.Pow
open Matrix Rat Set


/--
attribute generated:
- [path](?lemma=Matrix.Lt0Sum.is.LeCeil_FloorDivSubMin_Add)
- [mp](?lemma=Matrix.LeCeil_FloorDivSubMin_Add.of.Lt0Sum)
- [mpr](?lemma=Matrix.Lt0Sum.of.LeCeil_FloorDivSubMin_Add)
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
  0 < ((𝟙[m, n] : α ^ [m, n]).band_part l u d i).sum ↔
    ⌈((↑(i - l) : ℤ) - ((i : ℤ) - l)) / (d : ℚ)⌉ ≤
      ⌊((↑((n - 1) ⊓ (i + u)) : ℤ) - ((i : ℤ) - l)) / (d : ℚ)⌋ := by
-- proof
  rw [Function.sum, finsum_eq_sum_of_fintype, BandPartGet1.eq.Stack_ToNatAnd_Dvd_AddSub]
  constructor
  ·
    intro hpos
    have hnn (k : Fin n) (_ : k ∈ Finset.univ) : 0 ≤
        ([a < m][b < n] (↑(Bool.toNat ((b - a : ℤ) ∈ Icc (-(l : ℤ)) u ∧ (d : ℤ) ∣ (b - a : ℤ) + l)) : α)) i k := by
      simp only [Matrix.of_apply]
      exact Nat.cast_nonneg' _
    obtain ⟨j, -, hj⟩ := (Finset.sum_pos_iff_of_nonneg hnn).mp hpos
    refine LeCeil_Floor.of.Any_And_Dvd_AddSub (l := l) (u := u) (i := ↑i) ⟨j, ?_⟩
    by_contra h
    simp only [Matrix.of_apply, decide_eq_false h, Bool.toNat_false, Nat.cast_zero] at hj
    exact lt_irrefl (0 : α) hj
  ·
    intro h_icc
    obtain ⟨j, hband, hdvd⟩ := Any_And_Dvd_AddSub.of.LeCeil_Floor (l := l) (u := u) (i := ↑i) h_icc
    refine Finset.sum_pos' (fun k _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    ·
      simp only [Matrix.of_apply]
      exact Nat.cast_nonneg' _
    ·
      simp only [Matrix.of_apply]
      rw [decide_eq_true ⟨hband, hdvd⟩]
      simp


-- created on 2026-12-09
