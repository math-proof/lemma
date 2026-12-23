import Lemma.Tensor.Resize_0.as.AppendCast_Repeat_0.of.GtLength_0
import Lemma.Tensor.SEqAppend.of.Eq_0
import Lemma.Tensor.GetRepeat.as.RepeatGet.of.GtGet_0.GtVal_0
import Lemma.Tensor.GetResize.as.ResizeGet.of.GtGet_0.GtVal_0
import Lemma.Tensor.SEq.of.All_SEqGetS.Eq.GtLength_0
open Bool List Nat Tensor


@[path]
private lemma main
  [Zero α]
  {s : List ℕ}
  {d : ℕ}
-- given
  (h_d : d < s.length)
  (X : Tensor α s)
  (n : ℕ) :
-- imply
  X.repeat ⟨d, h_d⟩ n ≃ X.resize ⟨d, h_d⟩ (n * s[d]) := by
-- proof
  induction d generalizing X s with
  | zero =>
    cases s with
    | nil =>
      exact absurd h_d (Nat.not_lt_zero 0)
    | cons k s =>
      have h0 : (k :: s).length > 0 := Nat.succ_pos _
      apply SEq.symm
      apply SEq.trans (Resize_0.as.AppendCast_Repeat_0.of.GtLength_0 h0 X (n * k))
      apply SEq.trans (SEqAppend.of.Eq_0.cons (by simp) _ _)
      apply SEqCast.of.SEq.Eq (by simp [Set_0.eq.Cons_Tail.of.GtLength_0 h0])
      if h_k : k = 0 then
        subst h_k
        simp only [Nat.mul_zero, List.getElem_cons_zero]
        apply SEq.of.All_SEqGetS.Eq.GtLength_0
          (A := X.repeat ⟨0, h0⟩ 0) (B := X.repeat ⟨0, h_d⟩ n) (Nat.succ_pos _) rfl
        intro i
        exact Fin.elim0 i
      else
        obtain ⟨k', hk⟩ : ∃ k', k = Nat.succ k' := by
          refine ⟨k - 1, ?_⟩
          exact (Nat.succ_pred_eq_of_ne_zero h_k).symm
        subst hk
        simp only [List.getElem_cons_zero]
        rw [EqDivMul.of.Ne_0 (Nat.succ_ne_zero k') n]
  | succ d ih =>
    match s with
    | nil =>
      exact absurd h_d (Nat.not_lt_zero (d + 1))
    | cons k s₀ =>
      apply SEq.of.All_SEqGetS.Eq.GtLength_0
        (A := X.repeat ⟨d + 1, h_d⟩ n)
        (B := X.resize ⟨d + 1, h_d⟩ (n * (k :: s₀)[d + 1]))
        (by rw [LengthSet.eq.Length]; grind) rfl
      intro i
      have h_dim : (⟨d + 1, h_d⟩ : Fin (k :: s₀).length).val > 0 := Nat.succ_pos d
      have h_d' : d < s₀.length := by
        simp only [List.length_cons] at h_d
        exact Nat.lt_of_succ_lt_succ h_d
      have h_head : ((k :: s₀).set (d + 1) (n * (k :: s₀)[(⟨d + 1, h_d⟩ : Fin (k :: s₀).length)]))[0] = (k :: s₀)[0] := by
        apply GetSet.eq.Get_0.of.Gt_0.GtLength_0 (by simp) (by omega)
      rw [GetRepeat.eq.Cast_RepeatGet.of.GtGet_0.GtVal_0.fin h_dim (by grind)]
      rw [GetResize.eq.Cast_ResizeGet.of.GtGet_0.GtVal_0.fin h_dim (by grind)]
      have h_i' : i.val < X.length := by
        change i.val < (k :: s₀)[0]
        simpa only [h_head] using i.isLt
      have := ih (X := X.get ⟨i, h_i'⟩) (s := s₀) h_d'
      aesop

@[path]
private lemma ndarray
  [Zero α]
  {s : List ℕ}
  {d : ℕ}
-- given
  (h_d : d < s.length)
  (X : NDArray α s)
  (n : ℕ) :
-- imply
  X.repeat ⟨d, h_d⟩ n ≃ X.resize ⟨d, h_d⟩ (n * s[d]) := by
-- proof
  induction d generalizing X s with
  | zero =>
    cases s with
    | nil =>
      exact absurd h_d (Nat.not_lt_zero 0)
    | cons k s =>
      have h0 : (k :: s).length > 0 := Nat.succ_pos _
      apply SEq.symm
      apply SEq.trans (Resize_0.as.AppendCast_Repeat_0.of.GtLength_0.ndarray h0 X (n * k))
      apply SEq.trans (SEqAppend.of.Eq_0.ndarray_cons (by simp) _ _)
      apply SEqCast.of.SEq.Eq (by simp [Set_0.eq.Cons_Tail.of.GtLength_0 h0])
      if h_k : k = 0 then
        subst h_k
        simp only [Nat.mul_zero, List.getElem_cons_zero]
        apply SEq.of.All_SEqGetS.Eq.GtLength_0.ndarray
          (A := X.repeat ⟨0, h0⟩ 0) (B := X.repeat ⟨0, h_d⟩ n) (Nat.succ_pos _) rfl
        intro i
        exact Fin.elim0 i
      else
        obtain ⟨k', hk⟩ : ∃ k', k = Nat.succ k' := by
          refine ⟨k - 1, ?_⟩
          exact (Nat.succ_pred_eq_of_ne_zero h_k).symm
        subst hk
        simp only [List.getElem_cons_zero]
        rw [EqDivMul.of.Ne_0 (Nat.succ_ne_zero k') n]
  | succ d ih =>
    match s with
    | nil =>
      exact absurd h_d (Nat.not_lt_zero (d + 1))
    | cons k s₀ =>
      apply SEq.of.All_SEqGetS.Eq.GtLength_0.ndarray
        (A := X.repeat ⟨d + 1, h_d⟩ n)
        (B := X.resize ⟨d + 1, h_d⟩ (n * (k :: s₀)[d + 1]))
        (by rw [LengthSet.eq.Length]; grind) rfl
      intro i
      have h_dim : (⟨d + 1, h_d⟩ : Fin (k :: s₀).length).val > 0 := Nat.succ_pos d
      have h_d' : d < s₀.length := by
        simp only [List.length_cons] at h_d
        exact Nat.lt_of_succ_lt_succ h_d
      have h_head : ((k :: s₀).set (d + 1) (n * (k :: s₀)[(⟨d + 1, h_d⟩ : Fin (k :: s₀).length)]))[0] = (k :: s₀)[0] := by
        apply GetSet.eq.Get_0.of.Gt_0.GtLength_0 (by simp) (by omega)
      have h_i : i.val < (k :: s₀)[0] := by
        simpa only [h_head] using i.isLt
      have h_rep := GetRepeat.as.RepeatGet.of.GtGet_0.GtVal_0.ndarray
        (d := (⟨d + 1, h_d⟩ : Fin (k :: s₀).length)) h_dim h_i X n
      have h_res := GetResize.as.ResizeGet.of.GtGet_0.GtVal_0.ndarray
        (d := (⟨d + 1, h_d⟩ : Fin (k :: s₀).length)) h_dim h_i X (n * (k :: s₀)[d + 1])
      have h_ih := ih (X := X.get ⟨i.val, by simpa [NDArray.length] using h_i⟩) (s := s₀) h_d'
      change (X.repeat ⟨d + 1, h_d⟩ n)[i] ≃ (X.resize ⟨d + 1, h_d⟩ (n * s₀[d]))[i]
      exact SEq.trans h_rep (SEq.trans h_ih h_res.symm)


-- created on 2026-07-30
-- updated on 2026-12-23
