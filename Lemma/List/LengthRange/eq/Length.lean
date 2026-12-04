module
public import Lemma.Int.EqSub.is.Eq_Add
public import Lemma.Rat.EqToNatCeil_0.of.Le
public import Lemma.List.LengthSlicedIndices'.eq.ToNatCeilDivSub.of.Gt_0.Le.Gt
public import Lemma.List.LengthSlicedIndices.eq.ToNatCeilDivSub.of.Gt_0.Le.Lt
open Int Rat List


@[path]
private lemma main
  {s : Slice} :
-- imply
  (s.range n).length = s.length n := by
-- proof
  unfold Slice.range Slice.length
  match s.step with
  | .ofNat step =>
    simp
    match step with
    | 0 =>
      simp
    | step + 1 =>
      simp
      let stop := Slice.Add_Mul_DivSub1Sign_2 n s.stop
      have h_stop_def : stop = Slice.Add_Mul_DivSub1Sign_2 n s.stop := rfl
      split_ifs with h_Ge
      ·
        simp
        simp only [
          ← h_stop_def,
          (show (stop.toNat : ℚ) ⊓ (n : ℚ) = stop.toNat.min n by simp),
          (show (step : ℚ) + 1 = step.succ by simp)
        ]
        rw [EqToNatCeil_0.of.Le (by simp_all)]
      ·
        simp only [
          ← h_stop_def,
          (show (stop.toNat : ℚ) ⊓ (n : ℚ) = stop.toNat.min n by simp),
          (show (step : ℚ) + 1 = step.succ by simp)
        ]
        apply LengthSlicedIndices.eq.ToNatCeilDivSub.of.Gt_0.Le.Lt (by simp_all) (by simp) (Nat.succ_pos _)
  | .negSucc step =>
    simp
    let start := Slice.Add_Mul_DivSub1Sign_2 n s.start + 1
    have h_start_def : start = Slice.Add_Mul_DivSub1Sign_2 n s.start + 1 := rfl
    split_ifs with h_Le
    ·
      simp
      simp only [
        ← h_start_def,
        (show (start.toNat : ℚ) ⊓ (n : ℚ) = start.toNat.min n by simp),
        (show (step : ℚ) + 1 = step.succ by simp)
      ]
      rw [EqToNatCeil_0.of.Le (by simp_all)]
    ·
      simp only [
        ← h_start_def,
        (show (start.toNat : ℚ) ⊓ (n : ℚ) = start.toNat.min n by simp),
        (show (step : ℚ) + 1 = step.succ by simp)
      ]
      rw [Eq_Sub.of.EqAdd h_start_def] at h_Le
      apply LengthSlicedIndices'.eq.ToNatCeilDivSub.of.Gt_0.Le.Gt (by simp_all) (by simp) (Nat.succ_pos _)


-- created on 2025-05-05
-- updated on 2026-12-04
