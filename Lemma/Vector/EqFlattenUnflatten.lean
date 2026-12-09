import Lemma.Vector.AppendValS.eq.Val.of.EqAdd
import Lemma.Vector.ValFlattenCons.eq.ValAppend_Flatten
import Lemma.Vector.Unflatten.eq.Cons_Unflatten.of.SEq_Append
import Lemma.Bool.HEq.of.SEq
open Vector Bool Nat


/--
attribute generated:
- [path](?lemma=Vector.EqFlattenUnflatten)
- [comm](?lemma=Vector.Eq_FlattenUnflatten)
-/
@[path, comm]
private lemma main
-- given
  (v : List.Vector α (m * n)) :
-- imply
  v.unflatten.flatten = v := by
-- proof
  induction m with
  | zero =>
    let ⟨v, h_v⟩ := v
    cases v
    simp only [List.Vector.unflatten, List.Vector.flatten]
    congr
    simp at h_v
  | succ m ih =>
    have h_sum : n + m * n = (m + 1) * n := by
      ring
    have h_append := AppendValS.eq.Val.of.EqAdd h_sum v
    have h_eq : (m + 1) * n - n = m * n := by
      ring_nf
      simp
    let v1 : List.Vector α (m * n) := cast (by rw [h_eq]) (List.Vector.drop n v)
    have h_v1 : (List.Vector.drop n v).val = v1.val := by
      simp [v1]
      congr
      simp [h_eq]
      grind
    rw [h_v1] at h_append
    have h_eq : n ⊓ (m + 1) * n = n := by
      simp
      linarith
    let v0 : List.Vector α n := cast (by rw [h_eq]) (List.Vector.take n v)
    have h_v0 : (List.Vector.take n v).val = v0.val := by
      simp [v0]
      congr
      simp [h_eq]
      grind
    rw [h_v0] at h_append
    have ih := ih v1
    have h_eq : (v0.val ++ v1.val).length = (m + 1) * n := by
      simp
      rw [h_sum]
    let v' : List.Vector α ((m + 1) * n) := ⟨v0.val ++ v1.val, h_eq⟩
    have h_v : v = v' := by
      apply Eq.of.Val
      rw [← h_append]
    rw [h_v]
    have h_v_append : v' ≃ v0 ++ v1 := by
      simp [v']
      simp [SEq]
      simp [AppendValS.eq.ValAppend]
      constructor
      .
        ring
      .
        apply HEq.of.Val
        simp
    rw [Unflatten.eq.Cons_Unflatten.of.SEq_Append h_v_append]
    have h_unflatten := ValFlattenCons.eq.ValAppend_Flatten v0 v1.unflatten
    rw [ih] at h_unflatten
    apply Eq.of.Val
    rw [h_unflatten]
    congr
    ·
      simp [Nat.succ_mul, Nat.add_comm]
    ·
      apply HEq.of.SEq h_v_append.symm

@[path, comm, Fun, Fun.comm]
private lemma Fun
-- given
  (v : Fin (m * n) → α) :
-- imply
  Function.flatten v.unflatten = v := by
-- proof
  funext i
  unfold Function.flatten Function.unflatten
  exact congrArg v (finProdFinEquiv.apply_symm_apply i)


-- created on 2025-05-31
-- updated on 2026-12-09
