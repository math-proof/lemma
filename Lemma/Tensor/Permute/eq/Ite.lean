import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Def.Tensor.Tensor_AppendRotate_1Drop.Nat
import Def.Tensor.Tensor_Swap_SubLength_2Sub_1
import Lemma.Bool.Cast.of.SEq.Eq
open List Bool Int Nat


@[path]
private lemma main
-- given
  (X : Tensor α s)
  (i : Fin s.length)
  (d : ℤ) :
-- imply
  X.permute i d =
    if h_k : d = 0 then
      cast (by simp_all [EqPermute]) X
    else if h_k : d > 0 then
      if h_d : i.val = 0 then
        cast (by have h_nat := show (d.toNat : ℤ) = d from (by omega); have h_size := show d.toNat + 1 = (d + 1).toNat from (by omega); simpa only [h_nat, h_size] using congrArg (Tensor α) (Permute.eq.AppendRotateTake___Drop.of.EqVal_0 h_d d.toNat).symm) (X.permuteHead (d + 1).toNat)
      else
        ⟨cast (by have h_nat := show (d.toNat : ℤ) = d from (by omega); have h_size := show d.toNat + 1 = (d + 1).toNat from (by omega); simpa only [h_nat, h_size] using congrArg (List.Vector α) (ProdPermute.eq.MulProd_ProdAppend i d.toNat).symm) ((X.data.splitAt i).map fun data => ((⟨data⟩ : Tensor α (s.drop i)).permuteHead (d + 1).toNat).data).flatten⟩
    else
      if h_d : i.val = s.length - 1 then
        cast (by have h_nat := show -(↑(-d).toNat : ℤ) = d from (by omega); have h_size := show (-d).toNat + 1 = (1 - d).toNat from (by omega); simpa only [h_nat, h_size] using congrArg (Tensor α) (Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1 h_d (-d).toNat).symm) ((X.permuteTail (1 - d).toNat))
      else
        ⟨cast (by have h_nat := show -(↑(-d).toNat : ℤ) = d from (by omega); have h_size := show (-d).toNat + 1 = (1 - d).toNat from (by omega); simpa only [h_nat, h_size] using congrArg (List.Vector α) (ProdPermute__Neg.eq.MulProd_ProdDrop i (-d).toNat).symm) ((⟨X.data.splitAt (i + 1)⟩ : Tensor (List.Vector α (s.drop (i + 1)).prod) (s.take (i + 1))).permuteTail (1 - d).toNat).data.flatten⟩ := by
-- proof
  unfold Tensor.permute
  match d with
  | Int.ofNat offset =>
    match offset with
    | 0 =>
      simp
    | Nat.succ offset =>
      simp
      split_ifs with h_d? h_offset h_offset
      ·
        linarith
      ·
        congr
      ·
        linarith
      ·
        congr
  | Int.negSucc offset =>
    have h_size : (1 - Int.negSucc offset).toNat = offset + 2 := by omega
    simp
    split_ifs with h_d
    ·
      apply Cast.of.SEq.Eq.left
      ·
        rw [NegSucc.eq.NegCoeAdd_1]
        rwa [Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1]
      ·
        rw [h_size]
    ·
      simp
      apply Cast.of.SEq.Eq.left (n := (s.permute i (-↑(offset + 1))).prod)
      ·
        rw [Permute__Neg.eq.Append_AppendRotateDropTake]
        simp
        rw [Nat.mul_assoc]
        congr 1
        have h_rot : (offset + 2) ⊓ (i.val + 1) - 1 = (offset + 1) ⊓ i.val := by omega
        simp [h_rot]
      ·
        rw [h_size]

@[path]
private lemma ndarray
-- given
  (X : NDArray α s)
  (i : Fin s.length)
  (d : ℤ) :
-- imply
  X.permute i d =
    if h_k : d = 0 then
      cast (by simp_all [EqPermute]) X
    else if h_k : d > 0 then
      if h_d : i.val = 0 then
        cast (by have h_nat := show (d.toNat : ℤ) = d from (by omega); have h_size := show d.toNat + 1 = (d + 1).toNat from (by omega); simpa only [h_nat, h_size] using congrArg (NDArray α) (Permute.eq.AppendRotateTake___Drop.of.EqVal_0 h_d d.toNat).symm) (X.permuteHead (d + 1).toNat)
      else
        ⟨cast (by have h_nat := show (d.toNat : ℤ) = d from (by omega); have h_size := show d.toNat + 1 = (d + 1).toNat from (by omega); simpa only [h_nat, h_size] using congrArg (fun n => Fin n → α) (ProdPermute.eq.MulProd_ProdAppend i d.toNat).symm)
          (Function.flatten fun j =>
            (NDArray.permuteHead (s := s.drop i)
              (X := ⟨Function.splitAt X.data i j⟩) (d + 1).toNat).data)⟩
    else
      if h_d : i.val = s.length - 1 then
        cast (by have h_nat := show -(↑(-d).toNat : ℤ) = d from (by omega); have h_size := show (-d).toNat + 1 = (1 - d).toNat from (by omega); simpa only [h_nat, h_size] using congrArg (NDArray α) (Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1 h_d (-d).toNat).symm) ((X.permuteTail (1 - d).toNat))
      else
        ⟨cast (by have h_nat := show -(↑(-d).toNat : ℤ) = d from (by omega); have h_size := show (-d).toNat + 1 = (1 - d).toNat from (by omega); simpa only [h_nat, h_size] using congrArg (fun n => Fin n → α) (ProdPermute__Neg.eq.MulProd_ProdDrop i (-d).toNat).symm)
          (Function.flatten
            (NDArray.permuteTail (X := (⟨Function.splitAt X.data (i + 1)⟩ :
              NDArray (Fin (s.drop (i + 1)).prod → α) (s.take (i + 1)))) (1 - d).toNat).data)⟩ := by
-- proof
  unfold NDArray.permute Function.map
  match d with
  | Int.ofNat offset =>
    match offset with
    | 0 =>
      simp
    | Nat.succ offset =>
      simp
      split_ifs with h_d? h_offset h_offset
      ·
        linarith
      ·
        congr
      ·
        linarith
      ·
        congr
  | Int.negSucc offset =>
    have h_size : (1 - Int.negSucc offset).toNat = offset + 2 := by omega
    simp
    split_ifs with h_d
    ·
      apply Cast.of.SEq.Eq.left
      ·
        rw [NegSucc.eq.NegCoeAdd_1]
        rwa [Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1]
      ·
        rw [h_size]
    ·
      simp
      apply Cast.of.SEq.Eq.left (Vector := fun k => Fin k → α)
      ·
        have hi1 : i.val + 1 ≤ s.length := by omega
        rw [List.length_take, Nat.min_eq_left hi1]
        have hperm := Permute__Neg.eq.Append_AppendRotateDropTake (s := s) i (offset + 1)
        rw [NegSucc.eq.NegCoeAdd_1]
        rw [hperm]
        simp
        rw [Nat.mul_assoc]
        congr 1
        have h_rot : (offset + 2) ⊓ (i.val + 1) - 1 = (offset + 1) ⊓ i.val := by omega
        simp [h_rot]
      ·
        rw [h_size]


-- created on 2025-07-14
-- updated on 2026-12-11
