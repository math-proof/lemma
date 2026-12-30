import Lemma.Tensor.GetResize_0.as.Get.of.GtLength_0
import Lemma.Nat.EqMax
import Lemma.Tensor.SEqOfVectorS.of.SEq
import Lemma.Tensor.SEqToVectorS.of.SEq
import Lemma.Vector.SEqMap₂S.of.All_Eq.SEq.SEq
import Def.Tensor_Append.Tensor_AppendBroadcastShape.EqLengthS.Tensor_Append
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
  let Xs : List.Vector (Tensor α (s ++ [m, n]).tail) s[0] := cast (by rw [HeadD.eq.Get_0.GtLength_0 (by grind), TailAppend.eq.AppendTail.of.GtLength_0 (by grind), GetAppend.eq.Get.of.GtLength (by grind)]) X.toVector
  let Ys : List.Vector (Tensor α (s' ++ [n, k]).tail) s[0] := cast (by rw [HeadD.eq.Get_0.GtLength_0 (by grind), TailAppend.eq.AppendTail.of.GtLength_0 (by grind), GetAppend.eq.Get.of.GtLength (by grind), ← h_0]) Y.toVector
  X.matmul Y (by grind) ≃ Tensor.OfVector (List.Vector.map₂ (fun X Y => Tensor.matmul (cast (congrArg (Tensor α) (show (s ++ [m, n]).tail = s.tail ++ [m, n] by grind)) X) (cast (congrArg (Tensor α) (show (s' ++ [n, k]).tail = (s'.tail ++ [n, k]) by grind)) Y) (by grind)) Xs Ys) := by
-- proof
  have h_pos := h
  have h_len := h_length
  simp
  match s, s' with
  | [], [] =>
    contradiction
  | s₀ :: s, s'₀ :: s' =>
    conv_lhs => unfold Tensor.matmul
    simp
    apply SEqCast.of.SEq.Eq
    ·
      simp [List.broadcast_shape]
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
  let Xs : Fin s[0] → NDArray α (s ++ [m, n]).tail := cast (by rw [HeadD.eq.Get_0.GtLength_0 (by grind), TailAppend.eq.AppendTail.of.GtLength_0 (by grind), GetAppend.eq.Get.of.GtLength (by grind)]) X.toVector
  let Ys : Fin s[0] → NDArray α (s' ++ [n, k]).tail := cast (by rw [HeadD.eq.Get_0.GtLength_0 (by grind), TailAppend.eq.AppendTail.of.GtLength_0 (by grind), GetAppend.eq.Get.of.GtLength (by grind), ← h_0]) Y.toVector
  X.matmul Y (by grind) ≃ NDArray.OfVector (Function.map₂ Xs (fun X Y => NDArray.matmul (cast (congrArg (NDArray α) (show (s ++ [m, n]).tail = s.tail ++ [m, n] by grind)) X) (cast (congrArg (NDArray α) (show (s' ++ [n, k]).tail = (s'.tail ++ [n, k]) by grind)) Y) (by grind)) Ys) := by
-- proof
  simp
  match s, s' with
  | [], [] =>
    contradiction
  | s₀ :: s, s'₀ :: s' =>
    have h0 : s'₀ = s₀ := by simpa using h_0.symm
    subst s'₀
    let Xs : Fin s₀ → NDArray α (s ++ [m, n]) := X.toVector
    let Ys : Fin s₀ → NDArray α (s' ++ [n, k]) := Y.toVector
    let f (X : NDArray α (s ++ [m, n])) (Y : NDArray α (s' ++ [n, k])) : NDArray α (List.broadcast_shape s s' ++ [m, k]) :=
      NDArray.matmul X Y (by simpa using h_length)
    change (X.matmul Y (by grind)) ≃ NDArray.OfVector (Function.map₂ Xs f Ys)
    conv_lhs => unfold NDArray.matmul
    simp (config := { zeta := false })
    apply SEqCast.of.SEq.Eq
    ·
      simp [List.broadcast_shape]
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
      let X_1 : NDArray α (s₀ ⊔ s₀ :: s ++ [m, n]) := X.resize ⟨0, by simp⟩ (s₀ ⊔ s₀)
      let Y_1 : NDArray α (s₀ ⊔ s₀ :: s' ++ [n, k]) := Y.resize ⟨0, by simp⟩ (s₀ ⊔ s₀)
      have hXs : SEq (Vector := fun k => Fin k → NDArray α (s ++ [m, n])) X_1.toVector Xs := by
        change SEq (Vector := fun k => Fin k → NDArray α (s ++ [m, n])) X_1.toVector X.toVector
        exact Tensor.SEqToVectorS.of.SEq.ndarray (A := X_1) (B := X)
          (SEqResize_0.of.Eq_Get_0.GtLength_0.ndarray (n := s₀ ⊔ s₀) (by simp) (by simp) X)
      have hYs : SEq (Vector := fun d => Fin d → NDArray α (s' ++ [n, k])) Y_1.toVector Ys := by
        change SEq (Vector := fun d => Fin d → NDArray α (s' ++ [n, k])) Y_1.toVector Y.toVector
        exact Tensor.SEqToVectorS.of.SEq.ndarray (A := Y_1) (B := Y)
          (SEqResize_0.of.Eq_Get_0.GtLength_0.ndarray (n := s₀ ⊔ s₀) (by simp) (by simp) Y)
      have hfun_pt {d d' : ℕ} {β : Type _} {a : Fin d → β} {b : Fin d' → β}
        (heq : a ≍ b) (hn : d = d') (i : Fin d) : a i = b (Fin.cast hn i) := by
        have h1 : (cast (congrArg (fun k => Fin k → β) hn) a) ≍ b :=
          HEq.trans (cast_heq (congrArg (fun k => Fin k → β) hn) a) heq
        have h2 : cast (congrArg (fun k => Fin k → β) hn) a = b := h1.eq
        subst hn
        simpa using congrFun h2 i
      have hXs_pt (i : Fin (s₀ ⊔ s₀)) : X_1.toVector i = Xs ⟨i.val, by simpa using i.isLt⟩ := by
        obtain ⟨hn, hheq⟩ := hXs
        exact (hfun_pt hheq hn i).trans (congrArg Xs (Fin.ext rfl))
      have hYs_pt (i : Fin (s₀ ⊔ s₀)) : Y_1.toVector i = Ys ⟨i.val, by simpa using i.isLt⟩ := by
        obtain ⟨hn, hheq⟩ := hYs
        exact (hfun_pt hheq hn i).trans (congrArg Ys (Fin.ext rfl))
      apply SEq.of.All_SEqGetS.Eq.GtLength_0.ndarray (h_s := by simp) (h := by simp)
      intro t
      apply Bool.SEq.of.Eq
      let v (i : Fin (s₀ ⊔ s₀)) : NDArray α (List.broadcast_shape s s' ++ [m, k]) :=
        (X_1.get (Fin.cast (by simp [NDArray.length]) i)).matmul
          (Y_1.get (Fin.cast (by simp [NDArray.length]) i)) (by simpa using h_length)
      have hgA := GetOfVector.eq.Get.ndarray (v := v) (i := ⟨t.val, by simpa using t.isLt⟩)
      have hgB := GetOfVector.eq.Get.ndarray (v := Function.map₂ Xs f Ys)
        (i := ⟨t.val, by simpa using t.isLt⟩)
      simp only [GetElem.getElem] at hgA hgB
      change (NDArray.OfVector v).get ⟨t.val, by change t.val < s₀ ⊔ s₀; simpa using t.isLt⟩ =
        (NDArray.OfVector (Function.map₂ Xs f Ys)).get
          ⟨t.val, by change t.val < s₀; simpa using t.isLt⟩
      rw [hgA, hgB]
      have hrowX : X_1.get (Fin.cast (by simp [NDArray.length]) t) = X_1.toVector t := by
        have htv := GetToVector.eq.Get.ndarray (X := X_1) (Fin.cast (by simp [NDArray.length]) t)
        simp only [GetElem.getElem] at htv
        rw [← htv]
        congr 1
      have hrowY : Y_1.get (Fin.cast (by simp [NDArray.length]) t) = Y_1.toVector t := by
        have htv := GetToVector.eq.Get.ndarray (X := Y_1) (Fin.cast (by simp [NDArray.length]) t)
        simp only [GetElem.getElem] at htv
        rw [← htv]
        congr 1
      change v ⟨t.val, by simpa using t.isLt⟩ =
        f (Xs ⟨t.val, by simpa using t.isLt⟩)
          (Ys ⟨t.val, by simpa using t.isLt⟩)
      simp only [v, f, GetElem.getElem]
      have htB : (⟨t.val, by simpa [Nat.max_self] using t.isLt⟩ : Fin (s₀ ⊔ s₀)) = t := by
        apply Fin.ext
        rfl
      rw [htB]
      rw [hrowX, hrowY]
      rw [hXs_pt, hYs_pt]


-- created on 2026-01-11
-- updated on 2026-12-25
