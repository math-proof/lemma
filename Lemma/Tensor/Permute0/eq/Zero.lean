import Lemma.Tensor.PermuteHead0.eq.Zero
import Lemma.Tensor.PermuteTail0.eq.Zero
import Lemma.Tensor.EqCast_0'0.of.Eq
open Tensor Vector


@[path]
private lemma main
  [Zero α]
  {s : List ℕ}
-- given
  (i : Fin s.length) (d : ℤ) :
-- imply
  (0 : Tensor α s).permute i d = 0 := by
-- proof
  cases d with
  | ofNat d =>
    cases d with
    | zero =>
      simp only [Tensor.permute]
      rw [Tensor.EqCast_0'0.of.Eq (List.EqPermute i).symm]
    | succ d =>
      simp (config := { zeta := true }) only [Tensor.permute]
      split_ifs with h_i0
      · -- i.val = 0
        rw [PermuteHead0.eq.Zero]
        rw [Tensor.EqCast_0'0.of.Eq
          ((List.Permute.eq.AppendRotateTake___Drop.of.EqVal_0
            h_i0 (d + 1)).symm)]
      · -- i.val ≠ 0
        simp only [EqData0'0, EqSplitAt0_0, EqMap0_0.of.EqUFn_0, EqTensor0'0,
          PermuteHead0.eq.Zero, Flatten0.eq.Zero]
        apply Eq.of.EqDataS
        exact EqCast_0'0.of.Eq
          (List.ProdPermute.eq.MulProd_ProdAppend i (d + 1)).symm
  | negSucc d =>
    simp (config := { zeta := true }) only [Tensor.permute]
    split_ifs with h_il
    · -- i.val = s.length - 1
      rw [PermuteTail0.eq.Zero]
      rw [Tensor.EqCast_0'0.of.Eq (by
        rw [Int.NegSucc.eq.NegAdd_1]
        exact (List.Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1
          h_il (d + 1)).symm)]
    · -- i.val ≠ s.length - 1
      simp only [EqData0'0, EqSplitAt0_0, EqTensor0'0,
        PermuteTail0.eq.Zero, Flatten0.eq.Zero]
      apply Eq.of.EqDataS
      exact EqCast_0'0.of.Eq (by
        rw [Int.NegSucc.eq.NegCoeAdd_1]
        exact (List.ProdPermute__Neg.eq.MulProd_ProdDrop i (d + 1)).symm)

@[path]
private lemma ndarray
  [Zero α]
  {s : List ℕ}
-- given
  (i : Fin s.length) (d : ℤ) :
-- imply
  (0 : NDArray α s).permute i d = 0 := by
-- proof
  have hcast {m : ℕ} {s' : List ℕ} (h : m = s'.prod) :
    cast (congrArg (fun n => Fin n → α) h) (0 : Fin m → α) = 0 := by
    cases h
    rfl
  cases d with
  | ofNat d =>
    cases d with
    | zero =>
      simp only [NDArray.permute]
      rw [EqCast_0'0.of.Eq.ndarray (List.EqPermute i).symm]
    | succ d =>
      simp (config := { zeta := true }) only [NDArray.permute]
      split_ifs with h_i0
      ·
        rw [PermuteHead0.eq.Zero.ndarray]
        rw [EqCast_0'0.of.Eq.ndarray
          ((List.Permute.eq.AppendRotateTake___Drop.of.EqVal_0
            h_i0 (d + 1)).symm)]
      ·
        apply congrArg NDArray.mk
        funext j
        have hrow (a : Fin (s.take i.val).prod) :
          (⟨Function.splitAt (NDArray.data (0 : NDArray α s)) i.val a⟩ :
            NDArray α (s.drop i.val)).permuteHead (d + 2) = 0 := by
          apply PermuteHead0.eq.Zero.ndarray
        have hflat : (Function.flatten fun a =>
          ((⟨Function.splitAt (NDArray.data (0 : NDArray α s)) i.val a⟩ :
            NDArray α (s.drop i.val)).permuteHead (d + 2)).data) = 0 := by
          funext b
          simp only [hrow]
          rfl
        unfold Function.map
        rw [hflat]
        exact congrFun (hcast (s' := s.permute i (Int.ofNat (d + 1)))
          (List.ProdPermute.eq.MulProd_ProdAppend i (d + 1)).symm) j
  | negSucc d =>
    simp (config := { zeta := true }) only [NDArray.permute]
    split_ifs with h_il
    ·
      rw [PermuteTail0.eq.Zero.ndarray]
      have hperm := (List.Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1
        h_il (d + 1)).symm
      rw [EqCast_0'0.of.Eq.ndarray hperm]
    ·
      have hrows : (⟨Function.splitAt (NDArray.data (0 : NDArray α s)) (i.val + 1)⟩ :
        NDArray (Fin (s.drop (i.val + 1)).prod → α) (s.take (i.val + 1))) = 0 := rfl
      rw [hrows, PermuteTail0.eq.Zero.ndarray]
      apply congrArg NDArray.mk
      funext j
      exact congrFun (hcast (s' := s.permute i (Int.negSucc d))
        (List.ProdPermute__Neg.eq.MulProd_ProdDrop i (d + 1)).symm) j


-- created on 2026-09-16
-- updated on 2026-12-17
