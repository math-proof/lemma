import Mathlib
import Syntax.LinearAlgebra.Matrix.Pow
import Instance.GetElem.Matrix.Type.Function.Fun_True
open scoped InnerProductSpace
open InnerProductSpace


private lemma helper_main
  {n : ℕ} {A : ℝ ^ [n, n]}
-- given
  (h₀ : A.det ≠ 0) :
-- imply
  ∃ b o : ℝ ^ [n, n],
    (∀ i j : Fin n, j < i → b i j = 0) ∧ (∀ i : Fin n, b i i > 0) ∧
    (∀ i j : Fin n, ∑ a : Fin n, o a i * o a j = if i = j then 1 else 0) ∧ A = b * o := by
-- proof
  classical
  let f (i : Fin n) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 A[i.rev]
  have hf_apply : ∀ i c, f i c = A[i.rev] c := fun i c => rfl
  have hli : LinearIndependent ℝ f := by
    have h1 : LinearIndependent ℝ (fun i : Fin n => A[i]) := Matrix.linearIndependent_rows_of_det_ne_zero h₀
    have h2 : LinearIndependent ℝ (fun i : Fin n => A[i.rev]) := (linearIndependent_equiv Fin.revPerm).2 h1
    refine LinearIndependent.of_comp (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.toLinearMap h2
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  let U : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := gramSchmidtOrthonormalBasis hcard f
  have hU : ∀ i, U i = gramSchmidtNormed ℝ f i := fun i => by
    apply gramSchmidtOrthonormalBasis_apply hcard
    intro h0
    have := gramSchmidtNormed_unit_length (𝕜 := ℝ) i hli
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  let o : ℝ ^ [n, n] := fun j c => U (Fin.rev j) c
  let b : ℝ ^ [n, n] := fun i j => ⟪f (Fin.rev i), U (Fin.rev j)⟫_ℝ
  have hinner : ∀ x y : EuclideanSpace ℝ (Fin n), ⟪x, y⟫_ℝ = ∑ c, x c * y c := fun x y => by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun c _ => by simp [mul_comm]
  refine ⟨b, o, ?_, ?_, ?_, ?_⟩
  ·
    intro i j hji
    show ⟪f (Fin.rev i), U (Fin.rev j)⟫_ℝ = 0
    rw [real_inner_comm]
    exact gramSchmidtOrthonormalBasis_inv_triangular hcard f (Fin.rev_lt_rev.2 hji)
  ·
    intro i
    show 0 < ⟪f (Fin.rev i), U (Fin.rev i)⟫_ℝ
    set m := Fin.rev i
    have hgs : gramSchmidt ℝ f m ≠ 0 := gramSchmidt_ne_zero m hli
    have hkey : ⟪f m, gramSchmidt ℝ f m⟫_ℝ = ‖gramSchmidt ℝ f m‖ ^ 2 := by
      conv_lhs => rw [gramSchmidt_def'' ℝ f m]
      rw [inner_add_left, real_inner_self_eq_norm_sq, sum_inner]
      rw [Finset.sum_eq_zero, add_zero]
      intro k hk
      rw [real_inner_smul_left, gramSchmidt_orthogonal ℝ f (Finset.mem_Iio.1 hk).ne, mul_zero]
    have hn : 0 < ‖gramSchmidt ℝ f m‖ := norm_pos_iff.2 hgs
    rw [hU, gramSchmidtNormed, real_inner_smul_right, hkey]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    positivity
  ·
    have hrow : o * o.transpose = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have := (orthonormal_iff_ite.1 U.orthonormal) (Fin.rev i) (Fin.rev j)
      rw [hinner] at this
      simp only [Matrix.transpose_apply]
      rw [show (∑ c, o i c * o j c) = ∑ c, U (Fin.rev i) c * U (Fin.rev j) c from rfl, this]
      simp [Fin.rev_inj]
    have hcol : o.transpose * o = 1 := mul_eq_one_comm.1 hrow
    intro i j
    have := congrFun (congrFun hcol i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa only [Matrix.transpose_apply] using this
  ·
    ext i c
    rw [Matrix.mul_apply]
    show A[i] c = ∑ j, ⟪f (Fin.rev i), U (Fin.rev j)⟫_ℝ * U (Fin.rev j) c
    have hsum : (∑ j, ⟪U j, f (Fin.rev i)⟫_ℝ • U j) = f (Fin.rev i) := U.sum_repr' (f (Fin.rev i))
    have h2 : (f (Fin.rev i)) c = A[i] c := by rw [hf_apply, Fin.rev_rev]
    rw [Fintype.sum_equiv Fin.revPerm (fun j => ⟪f (Fin.rev i), U (Fin.rev j)⟫_ℝ * U (Fin.rev j) c)
      (fun j => ⟪U j, f (Fin.rev i)⟫_ℝ * U j c) (fun j => by simp [Fin.revPerm_apply, real_inner_comm])]
    rw [← h2]
    conv_lhs => rw [← hsum]
    simp
/--
[Matrix_exists_upperTriangular_pos_diag_mul_orthogonal_eq_of_det_ne_zero](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_Matrix_exists_upperTriangular_pos_diag_mul_orthogonal_eq_of_det_ne_zero.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {A : ℝ ^ [n, n]}
-- given
  (h₀ : A.det ≠ 0) :
-- imply
  ∃ b o : ℝ ^ [n, n],
      (∀ i j : Fin n, j < i → b i j = 0) ∧ (∀ i : Fin n, b i i > 0) ∧
      (∀ i j : Fin n, ∑ a : Fin n, o a i * o a j = if i = j then 1 else 0) ∧ A = b * o :=
-- proof
  helper_main h₀


-- created on 2026-10-23
-- updated on 2026-12-17
