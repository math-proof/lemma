import Lemma.Tensor.Pad1.eq.AppendReplicateSub1Pad1.of.Le.Le_Length
import Lemma.Tensor.WrapFlatAppendReplicate1.eq.WrapFlat
open Tensor


@[path]
private lemma main
  {n m : ℕ}
  {s o : List ℕ}
-- given
  (hn : s.length ≤ n)
  (hm : n ≤ m)
  (hout : o.length = n)
  (i : ℕ) :
-- imply
  List.wrapFlat (pad1 s m) (pad1 o m) i = List.wrapFlat (pad1 s n) o i := by
-- proof
  rw [Pad1.eq.AppendReplicateSub1Pad1.of.Le.Le_Length s hn hm]
  have : pad1 o m = List.replicate (m - n) 1 ++ o := by
    simp [pad1, hout]
  rw [this, WrapFlatAppendReplicate1.eq.WrapFlat]


-- created on 2026-10-07
-- updated on 2026-12-29
