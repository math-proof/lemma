import Lemma.Tensor.Dot
import Lemma.Tensor.Dot.eq.TensorDotDataS
import Lemma.Tensor.Ge0Mul.is.Ge0MulDataS
import Lemma.Tensor.Le0Mul.is.Le0MulDataS
import Lemma.Tensor.XEq.is.XEqDataS
import Lemma.Vector.XEqDotS.of.XEq.OrAll_NotInfinite.All_Imp_XEqInvS
open Nat Tensor Vector


@[path]
private lemma main
  {A B C : Tensor ℝ* [n]}
-- given
  (h_xinfty : ∀ i : Fin n, (C.data[i] → ∞) → A.data[i]⁻¹ ≈ B.data[i]⁻¹)
  (h_or : (∀ i : Fin n, ¬((B * C).data[i] → ∞)) ∨ B * C ≥ 0 ∨ B * C ≤ 0)
  (h : A ≈ B) :
-- imply
  A ⬝ᵥ C ≈ B ⬝ᵥ C := by
-- proof
  rw [Dot.eq.TensorDotDataS, Dot.eq.TensorDotDataS]
  apply XEq.of.XEqDataS
  apply XEq.of.All_XEqGetS.fin
  intro i
  fin_cases i
  apply XEqDotS.of.XEq.OrAll_NotInfinite.All_Imp_XEqInvS (fun i h_inf => h_xinfty ⟨i, by grind⟩ h_inf) _ (XEqDataS.of.XEq h)
  obtain h_fin | h_ge | h_le := h_or
  ·
    refine Or.inl fun i hi => h_fin ⟨i, by grind⟩ ?_
    simpa [DataMul.eq.MulDataS]
  ·
    exact Or.inr (Or.inl (Le0MulDataS.of.Le0Mul h_ge))
  ·
    exact Or.inr (Or.inr (Ge0MulDataS.of.Ge0Mul h_le))

@[path]
private lemma ndarray
  {A B C : NDArray ℝ* [n]}
-- given
  (h_xinfty : ∀ i : Fin n,
    (C.data ⟨i.val, by simp [List.prod_cons]⟩ → ∞) →
      (A.data ⟨i.val, by simp [List.prod_cons]⟩)⁻¹ ≈
        (B.data ⟨i.val, by simp [List.prod_cons]⟩)⁻¹)
  (h_or : (∀ i : Fin n,
    ¬((B * C).data ⟨i.val, by simp [List.prod_cons]⟩ → ∞)) ∨
    0 ≤ B * C ∨ 0 ≥ B * C)
  (h : A ≈ B) :
-- imply
  A ⬝ᵥ C ≈ B ⬝ᵥ C := by
-- proof
  have hdot : ∀ {k : ℕ} (f g : Fin k → ℝ*),
      f ⬝ᵥ g = ∑ i : Fin k, f[i] * g[i] := by
    intro k f g
    show NDArray.sum.go k (fun i => f[i] * g[i]) = ∑ i : Fin k, f[i] * g[i]
    induction k with
    | zero => simp [NDArray.sum.go.eq_1]
    | succ k ih =>
      rw [NDArray.sum.go.eq_2, Fin.sum_univ_succ]
      congr 1
      exact ih (fun i => f[i.succ]) (fun i => g[i.succ])
  rw [Dot.eq.TensorDotDataS.ndarray, Dot.eq.TensorDotDataS.ndarray]
  apply XEq.of.XEqDataS.ndarray
  apply Vector.XEq.of.All_XEqGetS.fun
  intro i
  fin_cases i
  change A.data ⬝ᵥ C.data ≈ B.data ⬝ᵥ C.data
  rw [hdot A.data C.data, hdot B.data C.data]
  rw [show (B * C).data = B.data * C.data from rfl] at h_or
  apply Vector.XEqDotS.of.XEq.OrAll_NotInfinite.All_Imp_XEqInvS.fun
    (fun j h_inf => h_xinfty ⟨j.val, by grind⟩ h_inf) _
    (XEqDataS.of.XEq.ndarray h)
  obtain h_fin | h_ge | h_le := h_or
  ·
    exact Or.inl fun j hj => h_fin ⟨j.val, by grind⟩ hj
  ·
    exact Or.inr (Or.inl (Le0MulDataS.of.Le0Mul.ndarray h_ge))
  ·
    exact Or.inr (Or.inr (Ge0MulDataS.of.Ge0Mul.ndarray h_le))

@[path]
private lemma left
  {A B C : Tensor ℝ* [n]}
-- given
  (h_xinfty : ∀ i : Fin n, (C.data[i] → ∞) → A.data[i]⁻¹ ≈ B.data[i]⁻¹)
  (h_or : (∀ i : Fin n, ¬((C * B).data[i] → ∞)) ∨ C * B ≥ 0 ∨ C * B ≤ 0)
  (h : A ≈ B) :
-- imply
  C ⬝ᵥ A ≈ C ⬝ᵥ B := by
-- proof
  rw [Tensor.Dot.comm]
  conv_rhs => rw [Tensor.Dot.comm]
  rw [_root_.mul_comm] at h_or
  apply main h_xinfty h_or h

@[path]
private lemma ndarray_left
  {A B C : NDArray ℝ* [n]}
-- given
  (h_xinfty : ∀ i : Fin n,
    (C.data ⟨i.val, by simp [List.prod_cons]⟩ → ∞) →
      (A.data ⟨i.val, by simp [List.prod_cons]⟩)⁻¹ ≈
        (B.data ⟨i.val, by simp [List.prod_cons]⟩)⁻¹)
  (h_or : (∀ i : Fin n,
    ¬((C * B).data ⟨i.val, by simp [List.prod_cons]⟩ → ∞)) ∨
    0 ≤ C * B ∨ 0 ≥ C * B)
  (h : A ≈ B) :
-- imply
  C ⬝ᵥ A ≈ C ⬝ᵥ B := by
-- proof
  rw [Tensor.Dot.ndarray_Comm]
  conv_rhs => rw [Tensor.Dot.ndarray_Comm]
  rw [_root_.mul_comm] at h_or
  exact ndarray h_xinfty h_or h


-- created on 2026-07-29
-- updated on 2026-12-25
