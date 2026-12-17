import Lemma.Tensor.EqGetStack
import Lemma.Tensor.GetGetSlice.eq.Get_Add.of.GtSubMin
import Lemma.Tensor.SEq.of.All_SEqGetS.Eq.Eq
open Bool Tensor


@[path]
private lemma main
  {n start stop k : ℕ}
-- given
  (h : (⟨start, stop, 1⟩ : Slice).length n = k)
  (f : ℕ → Tensor α s) :
-- imply
  ([i < n] f i)[start:stop] ≃ [i < k] f (i + start) := by
-- proof
  apply SEq.of.All_SEqGetS.Eq.Eq h rfl
  intro i
  apply SEq.of.Eq
  have hi : (i : ℕ) < stop ⊓ n - start := by
    simpa [List.LengthSlice.eq.SubMin] using i.isLt
  apply (GetGetSlice.eq.Get_Add.of.GtSubMin.fin hi ([i < n] f i)).trans
  simp [GetElem.getElem]
  apply Eq.trans (b := f (start + (i : ℕ)))
  ·
    apply EqGetStack.fun.fin (i := ⟨start + (i : ℕ), Nat.Lt.of.Lt_Min (Nat.LtAdd.of.Lt_Sub.left hi)⟩)
  ·
    rw [Nat.add_comm start]
    symm
    apply EqGetStack.fun.fin (fun t => f (t + start))

@[path]
private lemma ndarray
  {n start stop k : ℕ}
-- given
  (h : (⟨start, stop, 1⟩ : Slice).length n = k)
  (f : ℕ → NDArray α s) :
-- imply
  ([i : n] f i)[start:stop] ≃ [i : k] f (i + start) := by
-- proof
  apply SEq.of.All_SEqGetS.Eq.Eq.ndarray h rfl
  intro i
  let iK : Fin k := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt h⟩
  change ([i : n] f i)[start:stop][i] ＝ ([i : k] f (i + start))[iK]
  have hi : i.val < stop ⊓ n - start := by
    have hlen := h
    rw [List.LengthSlice.eq.SubMin] at hlen
    omega
  have hstart : start + i.val < n := by
    have hmin := Nat.min_le_right stop n
    omega
  let iN : Fin n := ⟨start + i.val, hstart⟩
  exact ⟨rfl, heq_of_eq ((GetGetSlice.eq.Get_Add.of.GtSubMin.ndarray
    (m := n) (n := stop) (j := start) (i := i.val) hi ([i : n] f i)).trans
    ((EqGetStack.ndarray_fun f iN).trans
    ((congrArg f (Nat.add_comm start i.val)).trans
      ((congrArg f (congrArg (fun q => q + start) rfl)).trans
        (EqGetStack.ndarray_fun (fun t => f (t + start)) iK).symm))))⟩


-- created on 2026-08-20
-- updated on 2026-12-17
