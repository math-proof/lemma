import Lemma.List.Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1
import Lemma.Int.AddToNatNeg.eq.ToNatSub.Le_0
import Lemma.Nat.EqMax.of.Ge
import Lemma.Int.GeNeg_0.Le_0
open List Int Nat


@[path]
private lemma main
  {s : List α}
  {i : Fin s.length}
  {d : ℤ}
-- given
  (h_d : d ≤ 0)
  (h_i : i.val = s.length - 1) :
-- imply
  s.permute i d = s.take (s.length - (1 - d).toNat) ++ (s.drop (s.length - (1 - d).toNat)).rotate ((1 - d).toNat ⊓ s.length - 1) := by
-- proof
  have := Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1 h_i (-d).toNat
  rw [AddToNatNeg.eq.ToNatSub.Le_0 h_d] at this
  simp [EqMax.of.Ge (GeNeg_0.Le_0 h_d)] at this
  simp [← this]


-- created on 2025-07-14
