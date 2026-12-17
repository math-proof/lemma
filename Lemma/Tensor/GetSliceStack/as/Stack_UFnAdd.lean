import Lemma.Tensor.SEq.of.All_SEqGetS.Eq.Eq
import Lemma.Tensor.EqGetStack
import Lemma.Tensor.GetGetSlice.eq.Get_Add.of.GtSubMin
open Bool Tensor List Vector Nat


@[path]
private lemma main
-- given
  (f : ℕ → Tensor α s) :
-- imply
  ([i < n + j] f i)[j :] ≃ [i < n] f (i + j) := by
-- proof
  have hlen : (⟨j, n + j, 1⟩ : Slice).length ([i < n + j] f i).length = n := by
    simp only [Tensor.length]
    rw [AddCoeS.eq.CoeAdd, LengthSlice.eq.SubMin]
    simp only [Nat.min_self]
    omega
  apply SEq.of.All_SEqGetS.Eq.Eq hlen rfl
  intro i
  apply Bool.SEq.of.Eq
  have hiN : i.val < n := Nat.lt_of_lt_of_eq i.isLt hlen
  apply (GetGetSlice.eq.Get_Add.of.GtSubMin.fin (m := n + j) (n := n + j) (j := j) (i := i.val)
    (by omega) ([i < n + j] f i)).trans
  apply Eq.trans (b := f (j + (i : ℕ)))
  ·
    apply EqGetStack.fun.fin (i := ⟨j + (i : ℕ), by omega⟩)
  ·
    rw [Nat.add_comm j]
    symm
    apply EqGetStack.fun.fin (fun t => f (t + j))

@[path]
private lemma ndarray
-- given
  (f : ℕ → NDArray α s)
  (n j : ℕ) :
-- imply
  ([i : n + j] f i)[j :] ≃ [i : n] f (i + j) := by
-- proof
  have hlen : (⟨j, n + j, 1⟩ : Slice).length ([i : n + j] f i).length = n := by
    simp only [NDArray.length]
    rw [AddCoeS.eq.CoeAdd, LengthSlice.eq.SubMin]
    simp only [Nat.min_self]
    omega
  have hrows : ∀ (i : Fin ((⟨j, n + j, 1⟩ : Slice).length ([i : n + j] f i).length))
    (iN : Fin n), iN.val = i.val →
    ([i : n + j] f i)[j :][i] ＝ ([i : n] f (i + j))[iN] := by
    intro i iN hval
    have hi : i.val < (n + j) ⊓ (n + j) - j := by
      have hiN := Nat.lt_of_lt_of_eq i.isLt hlen
      simp only [Nat.min_self]
      omega
    have hiJ : j + i.val < n + j := by omega
    let iJ : Fin (n + j) := ⟨j + i.val, hiJ⟩
    exact ⟨rfl, heq_of_eq ((GetGetSlice.eq.Get_Add.of.GtSubMin.ndarray
      (m := n + j) (n := n + j) (j := j) (i := i.val) hi ([i : n + j] f i)).trans
      ((EqGetStack.ndarray_fun f iJ).trans
        ((congrArg f (Nat.add_comm j i.val)).trans
          ((congrArg f (congrArg (fun k => k + j) hval.symm)).trans
            (EqGetStack.ndarray_fun (fun t => f (t + j)) iN).symm))))⟩
  exact SEq.of.All_SEqGetS.Eq.Eq.ndarray hlen rfl (fun i =>
    hrows i ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen⟩ rfl)


-- created on 2024-12-22
-- updated on 2026-12-17
