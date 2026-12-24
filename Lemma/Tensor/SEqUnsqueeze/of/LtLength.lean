import Lemma.List.EqInsertIdx.of.LtLength
import Lemma.List.InsertIdx.ne.Nil.of.Ne_Nil
import Lemma.Tensor.GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0
import Lemma.Tensor.SEq.of.All_SEqGetS.Eq.Ne_Nil
open Tensor List Vector Nat


@[path]
private lemma main
  {s : List ℕ}
  {d : ℕ}
-- given
  (h_d : s.length < d)
  (X : Tensor α s) :
-- imply
  X.unsqueeze d ≃ X := by
-- proof
  induction s generalizing d with
  | nil =>
    simp at h_d
    have h_nil := EqInsertIdx.of.LtLength (by simpa) 1 (s := []) (i := d)
    constructor
    ·
      assumption
    ·
      apply HEq.of.SEqDataS.Eq
      ·
        assumption
      ·
        apply SEq.of.All_EqGetS.Eq
        ·
          intro i
          have h_i := i.isLt
          simp [h_nil] at h_i
          rw [Unsqueeze.eq.TensorMap_FunGetData]
          simp [h_i]
          grind
        ·
          rw [h_nil]
  | cons s₀ s ih =>
    apply SEq.of.All_SEqGetS.Eq.Ne_Nil
    ·
      simp [InsertIdx.ne.Nil.of.Ne_Nil]
    ·
      intro i
      have h_d_pos := Gt_0.of.Gt h_d
      have h_i := i.isLt
      simp [LengthUnsqueeze.eq.Length.of.Gt_0 h_d_pos] at h_i
      simp [Length.eq.Get_0.of.Ne_Nil] at h_i
      have := GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0.fin (by simp) h_d_pos h_i X
      apply this.trans
      ·
        simp at h_d
        apply ih (by omega) (X.get ⟨i, h_i⟩)
      ·
        rw [EqInsertIdx.of.LtLength h_d]

@[path]
private lemma ndarray
  {s : List ℕ}
  {d : ℕ}
-- given
  (h_d : s.length < d)
  (X : NDArray α s) :
-- imply
  X.unsqueeze d ≃ X := by
-- proof
  induction s generalizing d with
  | nil =>
    simp at h_d
    have h_nil := EqInsertIdx.of.LtLength (by simpa) 1 (s := []) (i := d)
    constructor
    ·
      assumption
    ·
      apply HEq.of.SEqDataS.Eq.ndarray
      ·
        assumption
      ·
        apply SEq.of.All_EqGetS.Eq.fun (h_n := by rw [h_nil])
        intro i
        have h_i := i.isLt
        simp [h_nil] at h_i
        rw [Unsqueeze.eq.TensorMap_FunGetData.ndarray]
        simp [h_i]
        apply congrArg X.data
        apply Fin.ext
        simp
  | cons s₀ s ih =>
    apply SEq.of.All_SEqGetS.Eq.Ne_Nil.ndarray
    ·
      simp [InsertIdx.ne.Nil.of.Ne_Nil]
    ·
      intro i
      have h_d_pos := Gt_0.of.Gt h_d
      have h_i := i.isLt
      simp [LengthUnsqueeze.eq.Length.of.Gt_0.ndarray h_d_pos] at h_i
      simp [Length.eq.Get_0.of.Ne_Nil.ndarray] at h_i
      have := GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0.ndarray (by simp) h_d_pos h_i X
      apply this.trans
      ·
        simp at h_d
        apply ih (by omega) (X.get ⟨i, h_i⟩)
      ·
        rw [EqInsertIdx.of.LtLength h_d]


-- created on 2025-10-10
-- updated on 2026-12-24
