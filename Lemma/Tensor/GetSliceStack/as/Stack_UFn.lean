import Lemma.Tensor.SEq.of.All_SEqGetS.Eq.Eq
import Lemma.Tensor.EqGetStack
import Lemma.Tensor.GetGetSlice.eq.Get
open Tensor List


@[path]
private lemma main
-- given
  (f : ℕ → Tensor α s)
  (n j : ℕ):
-- imply
  ([i < n + j] f i)[:n] ≃ [i < n] f i := by
-- proof
  apply SEq.of.All_SEqGetS.Eq.Eq
  .
    aesop
  .
    intro j
    simp only [GetElem.getElem]
    conv_rhs => erw [EqGetStack.fun.fin]
    erw [GetGetSlice.eq.Get.fin]
    conv_lhs => erw [EqGetStack.fun.fin]
    rfl
  .
    simp [Tensor.length]
    rw [LengthSlice.eq.Min]
    simp

@[path]
private lemma ndarray
-- given
  (f : ℕ → NDArray α s)
  (n j : ℕ) :
-- imply
  ([i : n + j] f i)[:n] ≃ [i : n] f i := by
-- proof
  have hlen : (⟨0, n, 1⟩ : Slice).length ([i : n + j] f i).length = n := by
    simp only [NDArray.length]
    rw [LengthSlice.eq.Min]
    simp
  have hrows : ∀ (i : Fin ((⟨0, n, 1⟩ : Slice).length ([i : n + j] f i).length))
    (iN : Fin n), iN.val = i.val →
    ([i : n + j] f i)[:n][i] ＝ ([i : n] f i)[iN] := by
    intro i iN hval
    let iJ : Fin (n + j) := ⟨i.val, by have hi := iN.isLt; omega⟩
    exact ⟨rfl, heq_of_eq ((GetGetSlice.eq.Get.ndarray (X := [k : n + j] f k) (n := n) i).trans
      ((EqGetStack.ndarray_fun f iJ).trans
        ((congrArg f hval.symm).trans (EqGetStack.ndarray_fun f iN).symm)))⟩
  exact SEq.of.All_SEqGetS.Eq.Eq.ndarray hlen rfl (fun i =>
    hrows i ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen⟩ rfl)


-- created on 2025-10-01
-- updated on 2026-12-17
