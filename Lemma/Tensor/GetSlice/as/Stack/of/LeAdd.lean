import Lemma.Tensor.SEq.of.All_SEqGetS.Eq.Eq
import Lemma.Tensor.EqGetStack
import Lemma.Tensor.GetGetSlice.eq.Get_Add.of.GtSubMin
open Tensor List Bool Nat


/--
attribute generated:
- [path](?lemma=Tensor.GetSlice.as.Stack.of.LeAdd)
- [cast](?lemma=Tensor.GetSlice.eq.Cast_Stack.of.LeAdd)
-/
@[path, cast]
private lemma main
  {m n j : ℕ}
-- given
  (h : j + n ≤ m)
  (X : Tensor α (m :: s)) :
-- imply
  X[j : j + n] ≃ [i < n] X[j + (i : ℕ)]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt j) h) := by
-- proof
  have hm : X.length = m := Length.eq.Get_0.of.GtLength_0 (by simp) X
  have hlen : (⟨j, j + n, 1⟩ : Slice).length X.length = n := by
    simp only [hm]
    rw [AddCoeS.eq.CoeAdd (α := ℤ)]
    rw [LengthSlice.eq.SubMin]
    simp [Nat.min_eq_left h]
  apply SEq.of.All_SEqGetS.Eq.Eq hlen rfl
  intro i
  have hi : (i : ℕ) < (j + n) ⊓ m - j := by
    simpa [hlen, Nat.min_eq_left h] using i.isLt
  have hget := GetGetSlice.eq.Get_Add.of.GtSubMin (m := m) (n := j + n) (j := j) hi X
  apply SEq.of.Eq
  apply Eq.trans hget
  symm
  exact EqGetStack.fin (fun k : Fin n => X[j + (k : ℕ)]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt j) h)) ⟨i.val, by simpa [hlen] using i.isLt⟩

@[path]
private lemma ndarray
  {m n j : ℕ}
-- given
  (h : j + n ≤ m)
  (X : NDArray α (m :: s)) :
-- imply
  X[j : j + n] ≃ [i : n] X[j + (i : ℕ)]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt j) h) := by
-- proof
  have hlen : (⟨j, j + n, 1⟩ : Slice).length X.length = n := by
    simp only [NDArray.length]
    rw [AddCoeS.eq.CoeAdd (α := ℤ)]
    rw [LengthSlice.eq.SubMin]
    simp [Nat.min_eq_left h]
  have hlenC : (⟨j, j + n, 1⟩ : Slice).length m = n := by
    rw [AddCoeS.eq.CoeAdd (α := ℤ), LengthSlice.eq.SubMin]
    simp [Nat.min_eq_left h]
  suffices hrows : ∀ i : Fin ((⟨j, j + n, 1⟩ : Slice).length X.length),
      let iN : Fin n := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen⟩
      X[j : j + n][i] ＝ ([k : n] X[j + (k : ℕ)]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt j) h))[iN] by
    exact (SEq.of.All_SEqGetS.Eq.Eq.ndarray hlen rfl hrows)
  ·
    intro i
    let iN : Fin n := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen⟩
    have hi : (i : ℕ) < (j + n) ⊓ m - j := by
      have hi' : i.val < n := iN.isLt
      simp only [Nat.min_eq_left h]
      omega
    have hget := GetGetSlice.eq.Get_Add.of.GtSubMin.ndarray (m := m) (n := j + n) (j := j) hi X
    apply SEq.of.Eq
    apply Eq.trans hget
    symm
    exact EqGetStack.ndarray (fun k : Fin n => X[j + (k : ℕ)]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt j) h)) iN


-- created on 2023-03-18
-- updated on 2026-12-17
