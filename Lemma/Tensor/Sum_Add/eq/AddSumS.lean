import Lemma.Tensor.EqSumStack
import Lemma.Tensor.SumStack.eq.AddSumSStack
open Nat Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Sum_Add.eq.AddSumS)
- [comm](?lemma=Tensor.AddSumS.eq.Sum_Add)
-/
@[path, comm]
private lemma main
  [AddCommMonoid α]
-- given
  (A B : Fin n → Tensor α s) :
-- imply
  ∑ i < n, (A i + B i) = ∑ i < n, A i + ∑ i < n, B i := by
-- proof
  induction n generalizing s with
  | zero =>
    rw [Sum.eq.Zero]
    conv_rhs => rw [Sum.eq.Zero]
    conv_rhs =>
      arg 2
      rw [Sum.eq.Zero]
    grind
  | succ n ih =>
    have := SumStack.eq.AddSumSStack.fin (fun i : Fin (n + 1) => A i + B i)
    apply this.trans
    erw [ih]
    have := SumStack.eq.AddSumSStack.fin (fun i : Fin (n + 1) => A i)
    simp at this
    rw [this]
    have := SumStack.eq.AddSumSStack.fin (fun i : Fin (n + 1) => B i)
    simp at this
    rw [this]
    erw [Add_Add.eq.AddAdd]
    conv_rhs =>
      arg 1
      erw [AddAdd.comm]
    conv_rhs => erw [AddAdd.eq.Add_Add]
    congr 1
    repeat rw [EqSumStack.fn]
    rfl

@[path, comm]
private lemma ndarray
  [AddCommMonoid α]
-- given
  (A B : Fin n → NDArray α s) :
-- imply
  ([i : n] (A[i] + B[i])).sum 0 = ([i : n] A[i]).sum 0 + ([i : n] B[i]).sum 0 := by
-- proof
  apply congrArg NDArray.mk
  funext i
  have hgo : ∀ (k : ℕ) (f g : Fin k → α),
      NDArray.sum.go k (f + g) = NDArray.sum.go k f + NDArray.sum.go k g := by
    intro k
    induction k with
    | zero =>
      intro f g
      rw [NDArray.sum.go.eq_1, NDArray.sum.go.eq_1, NDArray.sum.go.eq_1]
      simp
    | succ k ih =>
      intro f g
      rw [NDArray.sum.go.eq_2, NDArray.sum.go.eq_2, NDArray.sum.go.eq_2]
      let f' (i : Fin k) : α := f ⟨i.val + 1, by omega⟩
      let g' (i : Fin k) : α := g ⟨i.val + 1, by omega⟩
      change f ⟨0, by omega⟩ + g ⟨0, by omega⟩ + NDArray.sum.go k (f' + g') =
        f ⟨0, by omega⟩ + NDArray.sum.go k f' + (g ⟨0, by omega⟩ + NDArray.sum.go k g')
      rw [ih]
      ac_rfl
  have hidx_lt : ∀ {k : ℕ} (i : Fin s.prod) (a : Fin k),
      a.val * s.prod + i.val < (k :: s).prod := by
    intro k i a
    have ha := a.isLt
    have hi := i.isLt
    simp only [List.prod_cons]
    nlinarith [Nat.zero_lt_of_lt ha, Nat.zero_lt_of_lt hi]
  have hsum_data : ∀ (k : ℕ) (X : Fin k → NDArray α s) (i : Fin s.prod),
      ((([a : k] X a).sum 0).data (Fin.cast (by simp) i)) =
        NDArray.sum.go k (fun a : Fin k => (X ⟨a.val, by simp⟩).data i) := by
    intro k X i
    rw [NDArray.sum.eq_1]
    simp only [List.length_cons, Nat.zero_lt_succ, dite_eq_left]
    cases Decidable.em (List.prod ((k :: s).drop (0 + 1)) = 0) with
    | inl hs =>
      exact Fin.elim0 ((show s.prod = 0 by simpa using hs) ▸ i)
    | inr hs =>
      rw [dite_eq_right hs]
      apply congrArg (NDArray.sum.go k)
      funext a
      simp only [Fin.val_cast, Nat.zero_add, List.drop_succ_cons,
        List.drop_zero, List.getElem_cons_zero]
      have hi : i.val < s.prod := i.isLt
      have hpos : 0 < s.prod := Nat.pos_of_ne_zero hs
      simp only [Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, Nat.zero_mul,
        Nat.zero_add, List.prod_cons]
      have hlt : (a.val * s.prod + i.val) / s.prod < k := by
        exact Nat.div_lt_of_lt_mul (n := s.prod) (k := k)
          (by simpa [Nat.mul_comm] using hidx_lt i a)
      change (X ⟨(a.val * s.prod + i.val) / s.prod, hlt⟩).data
        ⟨(a.val * s.prod + i.val) % s.prod, Nat.mod_lt _ hpos⟩ =
        (X ⟨a.val, by simp⟩).data i
      have hdiv : (a.val * s.prod + i.val) / s.prod = a.val := by
        rw [Nat.mul_comm a.val s.prod, Nat.mul_add_div hpos, Nat.div_eq_of_lt hi, Nat.add_zero]
      have hmod : (a.val * s.prod + i.val) % s.prod = i.val := by
        rw [Nat.mul_comm a.val s.prod, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
      simp only [hdiv, hmod]
  have hi : i.val < s.prod := by simpa using i.isLt
  let j : Fin s.prod := ⟨i.val, hi⟩
  change ((([a : n] (A[a] + B[a])).sum 0).data (Fin.cast (by simp) j)) =
    (([a : n] A[a]).sum 0).data (Fin.cast (by simp) j) +
    (([a : n] B[a]).sum 0).data (Fin.cast (by simp) j)
  rw [hsum_data, hsum_data, hsum_data]
  change NDArray.sum.go n (fun a : Fin n =>
      (A ⟨a.val, by simp⟩).data j + (B ⟨a.val, by simp⟩).data j) =
    NDArray.sum.go n (fun a : Fin n => (A ⟨a.val, by simp⟩).data j) +
    NDArray.sum.go n (fun a : Fin n => (B ⟨a.val, by simp⟩).data j)
  exact hgo n _ _


-- created on 2026-07-23
-- updated on 2026-12-24
