import Lemma.Tensor.GetResize_0.as.Get.of.GtLength_0
import Lemma.Nat.EqMax
import Lemma.Tensor.SEqOfVectorS.of.SEq
import Lemma.Tensor.SEqToVectorS.of.Eq
import Lemma.Vector.SEqMap₂S.of.All_Eq.SEq.SEq
import Instance.LinearAlgebra.Matrix.Matmul
open Bool List Nat Tensor Vector

@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h : s.length > 0)
  (h_length : s.length = s'.length)
  (h_0 : s[0] = s'[0])
  (X : Tensor α (s ++ [m, n]))
  (Y : Tensor α (s' ++ [n, k])) :
-- imply
  let Xs : List.Vector (Tensor α (s ++ [m, n]).tail) s[0] := cast
    (by
      rw [TailAppend.eq.AppendTail.of.GtLength_0 (by grind)]
      rw [HeadD.eq.Get_0.of.GtLength_0 (by grind)]
      rw [GetAppend.eq.Get.of.GtLength (by grind)]
    )
    X.toVector
  let Ys : List.Vector (Tensor α (s' ++ [n, k]).tail) s[0] := cast
    (by
      rw [TailAppend.eq.AppendTail.of.GtLength_0 (by grind)]
      rw [HeadD.eq.Get_0.of.GtLength_0 (by grind)]
      rw [GetAppend.eq.Get.of.GtLength (by grind)]
      rw [← h_0]
    )
    Y.toVector
  X.matmul Y (by grind) ≃ Tensor.OfVector (List.Vector.map₂ (fun X Y => Tensor.matmul (cast (congrArg (Tensor α) (show (s ++ [m, n]).tail = s.tail ++ [m, n] by grind)) X) (cast (congrArg (Tensor α) (show (s' ++ [n, k]).tail = (s'.tail ++ [n, k]) by grind)) Y) (by grind)) Xs Ys) := by
-- proof
  simp
  match s, s' with
  | [], [] =>
    contradiction
  | s₀ :: s, s'₀ :: s' =>
    conv_lhs => unfold Tensor.matmul
    simp
    apply SEqCast.of.SEq.Eq
    ·
      simp [Tensor.broadcast_shape]
      split_ifs with h1 h2
      ·
        simp
        grind
      ·
        simp
        grind
      ·
        simp
    ·
      simp at h_0
      subst h_0
      -- simp
      apply SEqOfVectorS.of.SEq
      apply SEqMap₂S.of.All_Eq.SEq.SEq
      ·
        intro t
        have h_t := t.isLt
        simp only [EqMax] at h_t
        have := GetToVector.eq.Get.fin (X := X.resize ⟨0, by grind⟩ (s₀ ⊔ s₀)) ⟨t, by simpa [Tensor.length] using h_t⟩
        simp at this
        rw [this]
        have := GetToVector.eq.Get.fin (X := Y.resize ⟨0, by grind⟩ (s₀ ⊔ s₀)) ⟨t, by simpa [Tensor.length] using h_t⟩
        simp at this
        rw [this]
        have := GetToVector.eq.Get.fin (X := X) ⟨t, by simpa [Tensor.length] using h_t⟩
        simp at this
        erw [this]
        have := GetToVector.eq.Get.fin (X := Y) ⟨t, by simpa [Tensor.length] using h_t⟩
        simp at this
        erw [this]
        have := GetResize_0.eq.Cast_Get.of.GtLength_0.fin (by grind) X ⟨t, by grind⟩ s₀
        simp at this
        erw [this]
        have := GetResize_0.eq.Cast_Get.of.GtLength_0.fin (by grind) Y ⟨t, by grind⟩ s₀
        simp at this
        erw [this]
      .
        rw [EqMax]
        have := Resize_0.eq.Cast.of.GtLength_0 (by grind) X
        simp at this
        rw [this]
        rfl
      .
        rw [EqMax]
        have := Resize_0.eq.Cast.of.GtLength_0 (by grind) Y
        simp at this
        rw [this]
        rfl

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h : s.length > 0)
  (h_length : s.length = s'.length)
  (h_0 : s[0] = s'[0])
  (X : NDArray α (s ++ [m, n]))
  (Y : NDArray α (s' ++ [n, k])) :
-- imply
  let Xs : Fin s[0] → NDArray α (s ++ [m, n]).tail := cast
    (by
      rw [TailAppend.eq.AppendTail.of.GtLength_0 (by grind)]
      rw [HeadD.eq.Get_0.of.GtLength_0 (by grind)]
      rw [GetAppend.eq.Get.of.GtLength (by grind)]
    )
    X.toVector
  let Ys : Fin s[0] → NDArray α (s' ++ [n, k]).tail := cast
    (by
      rw [TailAppend.eq.AppendTail.of.GtLength_0 (by grind)]
      rw [HeadD.eq.Get_0.of.GtLength_0 (by grind)]
      rw [GetAppend.eq.Get.of.GtLength (by grind)]
      rw [← h_0]
    )
    Y.toVector
  X.matmul Y (by grind) ≃ NDArray.OfVector (Function.map₂ Xs (fun X Y => NDArray.matmul (cast (congrArg (NDArray α) (show (s ++ [m, n]).tail = s.tail ++ [m, n] by grind)) X) (cast (congrArg (NDArray α) (show (s' ++ [n, k]).tail = (s'.tail ++ [n, k]) by grind)) Y) (by grind)) Ys) := by
-- proof
  simp
  match s, s' with
  | [], [] =>
    contradiction
  | s₀ :: s, s'₀ :: s' =>
    conv_lhs => unfold NDArray.matmul
    simp
    apply SEqCast.of.SEq.Eq
    ·
      simp [broadcast_shape]
      split_ifs with h1 h2
      ·
        simp
        grind
      ·
        simp
        grind
      ·
        simp
    ·
      simp at h_0
      subst h_0
      apply SEq.of.All_SEqGetS.Eq.GtLength_0.ndarray (h_s := by simp) (h := by simp)
      intro t
      apply Bool.SEq.of.Eq
      trace_state
      sorry

-- created on 2026-01-11
