import Lemma.Tensor.DataGet.eq.Get.of.EqData_Flatten
open Tensor Bool Nat


/--
attribute generated:
- [path](?lemma=Tensor.GetTensorFlatten.eq.TensorGet)
- [fin](?lemma=Tensor.GetTensorFlatten.eq.TensorGet.fin)
-/
@[path, fin]
private lemma main
-- given
  (v : List.Vector (List.Vector α s.prod) n)
  (i : Fin n) :
-- imply
  (⟨v.flatten⟩ : Tensor α (n :: s))[i] = ⟨v[i]⟩ := by
-- proof
  let X : Tensor α (n :: s) := ⟨v.flatten⟩
  have h_t : X = ⟨v.flatten⟩ := rfl
  rw [← h_t]
  apply Eq.of.EqDataS
  simp
  have h_eq := Eq.Eq.UFn h_t (·.data)
  simp at h_eq
  have := DataGet.eq.Get.of.EqData_Flatten h_eq i
  aesop

@[path]
private lemma ndarray
-- given
  (v : Fin n → (Fin s.prod → α))
  (i : Fin n) :
-- imply
  (⟨v.flatten⟩ : NDArray α (n :: s))[i] = ⟨v ⟨i.val, i.isLt⟩⟩ := by
-- proof
  let X : NDArray α (n :: s) := ⟨v.flatten⟩
  have h_t : X = ⟨v.flatten⟩ := rfl
  rw [← h_t]
  apply congrArg NDArray.mk
  exact DataGet.eq.Get.of.EqData_Flatten.ndarray (congrArg NDArray.data h_t) i


-- created on 2025-05-24
-- updated on 2026-12-13
