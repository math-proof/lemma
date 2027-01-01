import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.GeometryOfManifolds.code.MatrixGroupIntersections
open Matrix CompatibleTriple
open scoped Matrix


/--
[J_mul_left_cancel](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MatrixGroupIntersections.lean)
-/
@[path]
private lemma main
  [DecidableEq l]
  [Fintype l]
  {M N : Matrix (l ⊕ l) (l ⊕ l) ℝ}
-- given
  (h : J l ℝ * M = J l ℝ * N) :
-- imply
  M = N := by
-- proof
  have hJinv : (J l ℝ)⁻¹ * J l ℝ = 1 := nonsing_inv_mul _ (isUnit_det_J l ℝ)
  calc
    _ = (J l ℝ)⁻¹ * J l ℝ * M := by rw [hJinv, one_mul]
    _ = (J l ℝ)⁻¹ * (J l ℝ * N) := by rw [mul_assoc, ← h, ← mul_assoc]
    _ = N := by rw [← mul_assoc, hJinv, one_mul]

/--
[comm_J_transpose](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MatrixGroupIntersections.lean)
-/
@[path]
private lemma comm_J_transpose
  [DecidableEq l]
  [Fintype l]
  {A : Matrix (l ⊕ l) (l ⊕ l) ℝ}
-- given
  (h : A * J l ℝ = J l ℝ * A) :
-- imply
  Aᵀ * J l ℝ = J l ℝ * Aᵀ := by
-- proof
  have h1 : (A * J l ℝ)ᵀ = (J l ℝ * A)ᵀ := by rw [h]
  simp [transpose_mul] at h1
  exact h1.symm

/--
[O_cap_gl_sub_Sp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MatrixGroupIntersections.lean)
-/
@[path]
private lemma O_cap_gl_sub_Sp
  [DecidableEq l]
  [Fintype l]
  {A : Matrix (l ⊕ l) (l ⊕ l) ℝ}
-- given
  (h_O : A ∈ O2n l)
  (h_gl : A ∈ GLnC l) :
-- imply
  A ∈ Sp2n l := by
-- proof
  simp only [Sp2n, GLnC, O2n, Set.mem_ofPred_eq] at *
  calc
    _ = Aᵀ * (J l ℝ * A) := by rw [mul_assoc]
    _ = Aᵀ * (A * J l ℝ) := by rw [h_gl]
    _ = Aᵀ * A * J l ℝ := by rw [mul_assoc]
    _ = 1 * J l ℝ := by rw [h_O]
    _ = J l ℝ := by rw [one_mul]

/--
[sp_cap_O_sub_GL](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MatrixGroupIntersections.lean)
-/
@[path]
private lemma sp_cap_O_sub_GL
  [DecidableEq l]
  [Fintype l]
  {A : Matrix (l ⊕ l) (l ⊕ l) ℝ}
-- given
  (h_sp : A ∈ Sp2n l)
  (h_O : A ∈ O2n l) :
-- imply
  A ∈ GLnC l := by
-- proof
  simp only [Sp2n, GLnC, O2n, Set.mem_ofPred_eq] at *
  have hO' : A * Aᵀ = 1 := mul_eq_one_comm.mp h_O
  have h : A * (Aᵀ * J l ℝ * A) = J l ℝ * A := calc
    _ = A * Aᵀ * J l ℝ * A := by simp [Matrix.mul_assoc]
    _ = 1 * J l ℝ * A := by rw [hO']
    _ = J l ℝ * A := by rw [one_mul]
  rwa [h_sp] at h

/--
[sp_cap_O_eq_U](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MatrixGroupIntersections.lean)
-/
@[path]
private lemma sp_cap_O_eq_U
  [DecidableEq l]
  [Fintype l] :
-- imply
  Sp2n l ∩ O2n l = Un l := by
-- proof
  ext A
  simp only [Set.mem_inter_iff, Un]
  constructor
  ·
    intro ⟨h_sp, h_O⟩
    exact ⟨sp_cap_O_sub_GL h_sp h_O, h_O⟩
  ·
    intro ⟨h_gl, h_O⟩
    exact ⟨O_cap_gl_sub_Sp h_O h_gl, h_O⟩


-- created on 2026-10-23
-- updated on 2027-01-01
