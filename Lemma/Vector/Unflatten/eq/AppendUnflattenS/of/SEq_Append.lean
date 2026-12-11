import Lemma.Vector.GetAppend.eq.Get.of.Lt
import Lemma.Vector.Get_AddMul.eq.GetUnflatten.of.Lt
import Lemma.Vector.GetAppend.eq.Get_Sub.of.Lt_Add.Ge
import Lemma.Vector.Get.of.SEq.Lt
import Lemma.Nat.LtSub.is.Lt_Add.of.Ge
import Instance.HEqual.FunctionFin.FunctionFin
open Vector Nat


@[path]
private lemma main
  {v : List.Vector α ((m + n) * k)}
  {a : List.Vector α (m * k)}
  {b : List.Vector α (n * k)}
-- given
  (h : v ≃ a ++ b) :
-- imply
  v.unflatten = a.unflatten ++ b.unflatten := by
-- proof
  ext i j
  have hij := AddMul.lt.Mul i j
  have h_v := Get_AddMul.eq.GetUnflatten v i j
  simp [GetElem.getElem] at h_v
  rw [← h_v]
  simp [List.Vector.get]
  let ⟨i, h_i⟩ := i
  simp_all
  simp [List.Vector.get] at h_v
  repeat rw [GetVal.eq.Get.of.Lt (by simp_all)]
  if hi : i < m then
    have := GetAppend.eq.Get.of.Lt hi a.unflatten b.unflatten
    simp [GetElem.getElem] at this
    simp [List.Vector.get] at this
    simp only [GetElem.getElem]
    simp [List.Vector.get]
    simp [this]
    have := Get.of.SEq.Lt (i := i * k + j) (by linarith) h
    simp [GetElem.getElem] at this
    simp [List.Vector.get] at this
    rw [this]
    have h_ij := AddMul.lt.Mul.of.Lt hi j
    have := GetAppend.eq.Get.of.Lt h_ij a b
    simp [GetElem.getElem] at this
    simp [List.Vector.get] at this
    rw [this]
    have := Get_AddMul.eq.GetUnflatten.of.Lt hi a j
    simp [GetElem.getElem] at this
    simp [List.Vector.get] at this
    rw [this]
    grind
  else
    have hi := Ge.of.NotLt hi
    have := GetAppend.eq.Get_Sub.of.Lt_Add.Ge hi h_i a.unflatten b.unflatten
    simp [GetElem.getElem] at this
    simp [List.Vector.get] at this
    simp only [GetElem.getElem]
    simp [List.Vector.get]
    simp [this]
    have := Get.of.SEq.Lt (i := i * k + j) (by linarith) h
    simp [GetElem.getElem] at this
    simp [List.Vector.get] at this
    rw [this]
    have h_ij : i * k + j ≥ m * k := by
      nlinarith
    have := GetAppend.eq.Get_Sub.of.Lt_Add.Ge h_ij (by linarith) a b
    simp [GetElem.getElem] at this
    simp [List.Vector.get] at this
    rw [this]
    have h_i := LtSub.of.Lt_Add.Ge hi h_i
    rw [MulAdd.eq.AddMulS] at hij
    have hij := LtSub.of.Lt_Add.Ge (by linarith) hij
    have h_eq : i * k + j - m * k = (i - m) * k + j := by
      have : m * k ≤ i * k := Nat.mul_le_mul_right k hi
      rw [Nat.sub_mul]
      omega
    rw [h_eq] at hij
    have := Get_AddMul.eq.GetUnflatten.of.Lt h_i b
    simp [GetElem.getElem] at this
    simp [List.Vector.get] at this
    erw [← this]
    simp [h_eq]

@[path]
private lemma Fun
  {v : Fin ((m + n) * k) → α}
  {a : Fin (m * k) → α}
  {b : Fin (n * k) → α}
-- given
  (h : v ＝ (a ++ b)) :
-- imply
  v.unflatten = a.unflatten ++ b.unflatten := by
-- proof
  funext i j
  if hi : i.val < m then
    let i_m : Fin m := ⟨i.val, hi⟩
    have hi_eq : i = i_m.castAdd n := Fin.ext rfl
    rw [hi_eq]
    change v[finProdFinEquiv (i_m.castAdd n, j)] =
      Fin.append a.unflatten b.unflatten (i_m.castAdd n) j
    rw [Fin.append_left]
    rw [Get.of.SEq.Lt.fun h]
    have h_t : i_m.val * k + j.val < m * k := AddMul.lt.Mul.of.Lt hi j
    let t : Fin (m * k + n * k) := ⟨i_m.val * k + j.val, by omega⟩
    have h_idx : Fin.cast h.left (finProdFinEquiv (i_m.castAdd n, j)) = t := by
      apply Fin.ext
      simp [t, finProdFinEquiv]
      ring
    have h_read := congrArg (fun u : Fin (m * k + n * k) => (a ++ b)[u]) h_idx
    rw [h_read]
    exact (GetAppend.eq.Get.of.Lt.fun h_t a b).trans
      (Get_AddMul.eq.GetUnflatten.of.Lt.fun hi a j)
  else
    have hi : m ≤ i.val := Ge.of.NotLt hi
    have h_i_lt : i.val - m < n := LtSub.of.Lt_Add.Ge hi i.isLt
    let i_n : Fin n := ⟨i.val - m, h_i_lt⟩
    have hi_eq : i = i_n.natAdd m := Fin.ext (by simp [i_n, Nat.add_sub_cancel' hi])
    rw [hi_eq]
    change v[finProdFinEquiv (i_n.natAdd m, j)] =
      Fin.append a.unflatten b.unflatten (i_n.natAdd m) j
    rw [Fin.append_right]
    rw [Get.of.SEq.Lt.fun h]
    have h_t_lt : (i_n.natAdd m).val * k + j.val < m * k + n * k := by
      have := AddMul.lt.Mul (i_n.natAdd m) j
      simpa [Nat.add_mul] using this
    let t : Fin (m * k + n * k) := ⟨(i_n.natAdd m).val * k + j.val, h_t_lt⟩
    have h_idx : Fin.cast h.left (finProdFinEquiv (i_n.natAdd m, j)) = t := by
      apply Fin.ext
      simp [t, finProdFinEquiv, Fin.natAdd, Nat.add_mul]
      ring
    have h_read := congrArg (fun u : Fin (m * k + n * k) => (a ++ b)[u]) h_idx
    rw [h_read]
    have h_ge : m * k ≤ (i_n.natAdd m).val * k + j.val := by
      simp [Fin.natAdd]
      nlinarith [Nat.mul_le_mul_right k hi]
    have h_app := GetAppend.eq.Get_Sub.of.Lt_Add.Ge.fun (i := t) h_ge a b
    have h_eq : t.val - m * k = i_n.val * k + j.val := by
      simp only [t, Fin.natAdd, Nat.add_mul]
      rw [Nat.add_assoc, Nat.add_sub_cancel_left]
    simp only [h_eq] at h_app
    exact h_app.trans (Get_AddMul.eq.GetUnflatten.of.Lt.fun h_i_lt b j)


-- created on 2025-05-31
-- updated on 2026-12-08
