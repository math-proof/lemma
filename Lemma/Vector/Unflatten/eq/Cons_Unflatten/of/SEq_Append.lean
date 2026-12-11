import Lemma.Nat.AddAdd.eq.Add_Add
import Lemma.Vector.GetUnflatten.eq.Get_AddMul
import Lemma.Vector.Get.of.SEq_Append.Lt.Lt
import Lemma.Vector.Get_Add.eq.Get.of.SEq_Append.Lt.LtAdd
import Instance.HEqual.FunctionFin.FunctionFin
open Vector Nat


@[path]
private lemma main
  {v : List.Vector α ((m + 1) * n)}
  {head : List.Vector α n}
  {tail : List.Vector α (m * n)}
-- given
  (h : v ≃ head ++ tail) :
-- imply
  v.unflatten = head ::ᵥ tail.unflatten := by
-- proof
  ext i j
  have hij := AddMul.lt.Mul i j
  have h_v := Get_AddMul.eq.GetUnflatten v
  simp [GetElem.getElem] at h_v
  rw [← h_v]
  simp [List.Vector.get]
  let i' : ℕ := i
  have h_eq_i : i' = i := by
    rfl
  simp [← h_eq_i]
  match hi : i' with
  | 0 =>
    simp
    have hj : j < (m + 1) * n := by
      nlinarith
    have hj' := j.isLt
    have := Get.of.SEq_Append.Lt.Lt hj hj' h
    aesop
  | i + 1 =>
    simp [Nat.succ_mul, Nat.add_comm (i * n) n]
    simp [AddAdd.eq.Add_Add]
    simp [← h_eq_i] at hij
    rw [MulAdd_1.eq.AddMul, MulAdd_1.eq.AddMul] at hij
    rw [AddAdd.eq.Add_Add.comm] at hij
    have hij : i * n + j < m * n := by omega
    have h_eq := Get_Add.eq.Get.of.SEq_Append.Lt.LtAdd (show n + (i * n + j) < (m + 1) * n by linarith) hij h
    erw [GetUnflatten.eq.Get_AddMul tail ⟨i, by grind⟩]
    aesop

@[path]
private lemma Fun
  {v : Fin ((m + 1) * n) → α}
  {head : Fin n → α}
  {tail : Fin (m * n) → α}
-- given
  (h : v ＝ (head ++ tail)) :
-- imply
  v.unflatten = Function.cons head tail.unflatten := by
-- proof
  funext i j
  have h_unfl_eq : v.unflatten i j = v[finProdFinEquiv (i, j)] := rfl
  rw [h_unfl_eq]
  by_cases hi : i.val = 0
  · -- Case i = 0
    have h_i0 : i = 0 := Fin.ext hi
    subst h_i0
    have h_prod : (finProdFinEquiv ((0 : Fin (m + 1)), j)) =
        ⟨j.val, show j.val < (m + 1) * n by nlinarith [j.isLt]⟩ := by
      apply Fin.ext
      simp [finProdFinEquiv]
    have h_v_arg : v[finProdFinEquiv ((0 : Fin (m + 1)), j)] =
        v ⟨j.val, by nlinarith [j.isLt]⟩ := congrArg v h_prod
    rw [h_v_arg]
    have h_get0 : v ⟨j.val, by nlinarith [j.isLt]⟩ = head[j] := by
      have h' := Get.of.SEq_Append.Lt.Lt.fun (a := v) (b := head) (c := tail)
        (i := ⟨j.val, by nlinarith [j.isLt]⟩)
        (h₀ := j.isLt) (h₁ := h)
      simpa using h'
    rw [h_get0]
    rfl
  · -- Case i.val > 0
    have h_i_pos : 0 < i.val := by omega
    have h_i_dec : ∃ i' : Fin m, i = i'.succ := by
      refine ⟨⟨i.val - 1, ?_⟩, ?_⟩
      · omega
      · apply Fin.ext
        simp [Fin.succ]
        omega
    obtain ⟨i', rfl⟩ := h_i_dec
    have h_tail_idx : i'.val * n + j.val < m * n := AddMul.lt.Mul i' j
    have h_idx_val : (i'.val + 1) * n + j.val = n + (i'.val * n + j.val) := by ring
    have h_idx_in_tail : n + (i'.val * n + j.val) < (m + 1) * n := by
      nlinarith [i'.isLt, j.isLt]
    have h_idx2 : (i'.val + 1) * n + j.val < (m + 1) * n := by
      nlinarith [i'.isLt, j.isLt]
    have h_prod_succ : (finProdFinEquiv (i'.succ, j)) =
        ⟨(i'.val + 1) * n + j.val, h_idx2⟩ := by
      apply Fin.ext
      simp [finProdFinEquiv, Fin.succ]
      ring_nf
    have h_v_arg : v[finProdFinEquiv (i'.succ, j)] =
        v ⟨(i'.val + 1) * n + j.val, h_idx2⟩ := congrArg v h_prod_succ
    rw [h_v_arg]
    have h_v_eq_tail : v ⟨n + (i'.val * n + j.val), h_idx_in_tail⟩ =
        tail ⟨i'.val * n + j.val, h_tail_idx⟩ := by
      have h' := Get_Add.eq.Get.of.SEq_Append.Lt.LtAdd.fun
        (a := v) (b := head) (c := tail)
        (h₀ := h_idx_in_tail) (h₁ := h_tail_idx) (h₂ := h)
      simpa using h'
    have h_arg_shift : v ⟨(i'.val + 1) * n + j.val, h_idx2⟩ =
        v ⟨n + (i'.val * n + j.val), h_idx_in_tail⟩ := by
      apply congrArg v
      apply Fin.ext
      exact h_idx_val
    rw [h_arg_shift, h_v_eq_tail]
    have h_tail_unfl : tail.unflatten i' j = tail[finProdFinEquiv (i', j)] := by rfl
    have h_tail_prod : (finProdFinEquiv (i', j)) =
        ⟨i'.val * n + j.val, h_tail_idx⟩ := by
      apply Fin.ext
      simp [finProdFinEquiv]
      ring_nf
    have h_tail_unfl' : tail.unflatten i' j = tail ⟨i'.val * n + j.val, h_tail_idx⟩ := by
      rw [h_tail_unfl]
      exact congrArg tail h_tail_prod
    rw [h_tail_unfl'.symm]
    rfl


-- created on 2025-05-31
-- updated on 2026-12-09
