import Lemma.List.SetAppend.eq.Append_Set.of.GtLength
import Lemma.Tensor.SEqOfVectorS.of.SEq
import Lemma.Tensor.SEqResize_0.of.Eq_Get_0.GtLength_0
import Lemma.Tensor.SEqToVectorS.of.SEq
import Def.Tensor_Append.Tensor_AppendBroadcastShape.EqLengthS.Tensor_Append
open Bool List Tensor Vector
set_option maxHeartbeats 500000


/--
attribute generated:
- [path](?lemma=Tensor.Matmul.as.MatmulResizeS.of.Length.GtLength_0)
- [comm](?lemma=Tensor.MatmulResizeS.as.Matmul.of.Length.GtLength_0)
- [cast](?lemma=Tensor.Matmul.eq.Cast_MatmulResizeS.of.Length.GtLength_0)
-/
@[path, comm, cast]
private lemma main
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h : s.length > 0)
  (h_length : s.length = s'.length)
  (X : Tensor α (s ++ [m, n]))
  (Y : Tensor α (s' ++ [n, k])) :
-- imply
  let X' : Tensor α (s[0] ⊔ s'[0] :: s.tail ++ [m, n]) := cast (congrArg (Tensor α) (by rw [SetAppend.eq.Append_Set.of.GtLength (by grind)]; congr 1; simp; rw [Set_0.eq.Cons_Tail.of.GtLength_0 (by grind)])) (X.resize ⟨0, by grind⟩ (s[0] ⊔ s'[0]))
  let Y' : Tensor α (s[0] ⊔ s'[0] :: s'.tail ++ [n, k]) := cast (congrArg (Tensor α) (by rw [SetAppend.eq.Append_Set.of.GtLength (by grind)]; congr 1; simp; rw [Set_0.eq.Cons_Tail.of.GtLength_0 (by grind)])) (Y.resize ⟨0, by grind⟩ (s[0] ⊔ s'[0]))
  X.matmul Y (by grind) ≃ X'.matmul Y' (by grind) := by
-- proof
  have := h
  have := h_length
  intro X' Y'
  simp [X', Y']
  unfold matmul
  simp
  match s, s' with
  | s₀ :: s, s'₀ :: s' =>
    simp
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    ·
      simp [List.broadcast_shape]
      split_ifs with h h
      ·
        simp
        grind
      ·
        simp
        grind
      ·
        simp
    ·
      simp [List.broadcast_shape]
      split_ifs with h h
      ·
        simp
        grind
      ·
        simp
        grind
      ·
        simp
    ·
      apply SEqOfVectorS.of.SEq
      constructor
      ·
        simp
      ·
        congr 1
        ·
          simp
        ·
          apply HEq.SEq
          apply SEqToVectorS.of.SEq
          symm
          apply SEqResize_0.of.Eq_Get_0.GtLength_0
          .
            simp
          .
            simp
        ·
          apply HEq.SEq
          apply SEqToVectorS.of.SEq
          symm
          apply SEqResize_0.of.Eq_Get_0.GtLength_0
          .
            simp
          .
            simp

@[path, comm, cast]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h : s.length > 0)
  (h_length : s.length = s'.length)
  (X : NDArray α (s ++ [m, n]))
  (Y : NDArray α (s' ++ [n, k])) :
-- imply
  let X' : NDArray α (s[0] ⊔ s'[0] :: s.tail ++ [m, n]) := cast (congrArg (NDArray α) (by rw [SetAppend.eq.Append_Set.of.GtLength (by grind)]; congr 1; simp; rw [Set_0.eq.Cons_Tail.of.GtLength_0 (by grind)])) (X.resize ⟨0, by grind⟩ (s[0] ⊔ s'[0]))
  let Y' : NDArray α (s[0] ⊔ s'[0] :: s'.tail ++ [n, k]) := cast (congrArg (NDArray α) (by rw [SetAppend.eq.Append_Set.of.GtLength (by grind)]; congr 1; simp; rw [Set_0.eq.Cons_Tail.of.GtLength_0 (by grind)])) (Y.resize ⟨0, by grind⟩ (s[0] ⊔ s'[0]))
  X.matmul Y (by grind) ≃ X'.matmul Y' (by grind) := by
-- proof
  have := h
  have := h_length
  intro X' Y'
  simp [X', Y']
  unfold NDArray.matmul
  simp
  match s, s' with
  | s₀ :: s, s'₀ :: s' =>
    simp
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    ·
      simp [List.broadcast_shape]
      split_ifs with h h
      ·
        simp
        grind
      ·
        simp
        grind
      ·
        simp
    ·
      simp [List.broadcast_shape]
      split_ifs with h h
      ·
        simp
        grind
      ·
        simp
        grind
      ·
        simp
    ·
      have hcast : ∀ {tail : List ℕ} {n n' : ℕ} (hn : n = n') (g : Fin n' → NDArray α tail),
          NDArray.OfVector (fun i => g[Fin.cast hn i]) ≃ NDArray.OfVector g := by
        intro tail n n' hn g
        cases hn
        apply SEqOfVectorS.of.SEq.ndarray
        intro i
        exact SEq.rfl _
      have hmax : s₀ ⊔ s'₀ = (s₀ ⊔ s'₀ ⊔ (s₀ ⊔ s'₀)) := (max_self _).symm
      apply SEq.trans
      swap
      · apply hcast hmax
      ·
        apply SEqOfVectorS.of.SEq.ndarray
        intro i
        have h_shapeX : (s₀ :: s ++ [m, n]).set 0 (s₀ ⊔ s'₀) = s₀ ⊔ s'₀ :: s ++ [m, n] := by
          rw [Set_0.eq.Cons_Tail.of.GtLength_0 (by grind)]
          simp
        let X'' : NDArray α (s₀ ⊔ s'₀ :: s ++ [m, n]) :=
          cast (congrArg (NDArray α) h_shapeX) (X.resize ⟨0, by grind⟩ (s₀ ⊔ s'₀))
        have hXslice :
          (X.resize ⟨0, by grind⟩ (s₀ ⊔ s'₀)).get (Fin.cast (by simp [NDArray.length]) i) ≃
            (X''.resize ⟨0, by grind⟩ (s₀ ⊔ s'₀ ⊔ (s₀ ⊔ s'₀))).get
              (Fin.cast (by simp [NDArray.length]) (Fin.cast hmax i)) := by
          symm
          apply SEq.trans
          ·
            apply SEqGetS.of.SEq.GtLength.ndarray (by simp [NDArray.length]; grind)
            apply SEqResize_0.of.Eq_Get_0.GtLength_0.ndarray (by simp)
            simp [max_self]
          ·
            apply SEqGetS.of.SEq.GtLength.ndarray (by simp [NDArray.length]; grind)
            apply SEqCast.of.Eq h_shapeX (X.resize ⟨0, by grind⟩ (s₀ ⊔ s'₀))
        have h_shapeY : (s'₀ :: s' ++ [n, k]).set 0 (s₀ ⊔ s'₀) = s₀ ⊔ s'₀ :: s' ++ [n, k] := by
          rw [Set_0.eq.Cons_Tail.of.GtLength_0 (by grind)]
          simp
        let Y'' : NDArray α (s₀ ⊔ s'₀ :: s' ++ [n, k]) :=
          cast (congrArg (NDArray α) h_shapeY) (Y.resize ⟨0, by grind⟩ (s₀ ⊔ s'₀))
        have hYslice :
          (Y.resize ⟨0, by grind⟩ (s₀ ⊔ s'₀)).get (Fin.cast (by simp [NDArray.length]) i) ≃
            (Y''.resize ⟨0, by grind⟩ (s₀ ⊔ s'₀ ⊔ (s₀ ⊔ s'₀))).get
              (Fin.cast (by simp [NDArray.length]) (Fin.cast hmax i)) := by
          symm
          apply SEq.trans
          ·
            apply SEqGetS.of.SEq.GtLength.ndarray (by simp [NDArray.length]; grind)
            apply SEqResize_0.of.Eq_Get_0.GtLength_0.ndarray (by simp)
            simp [max_self]
          ·
            apply SEqGetS.of.SEq.GtLength.ndarray (by simp [NDArray.length]; grind)
            apply SEqCast.of.Eq h_shapeY (Y.resize ⟨0, by grind⟩ (s₀ ⊔ s'₀))
        apply Bool.SEq.of.Eq
        erw [Bool.Eq.of.SEq hXslice, Bool.Eq.of.SEq hYslice]
        rfl


-- created on 2026-07-17
-- updated on 2026-12-24
