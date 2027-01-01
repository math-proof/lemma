import Mathlib
import Initialize.Tactic.Attr.Basic
import Syntax.Term.Pow_Prod
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt


/--
[vertex_integral_of_det_pm_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/Polyhedra/IntegralVertex.lean)
-/
@[path]
private lemma main
  {m n : ℕ}
  {A : ℤ ^ (m × n)}
  {b : Fin m → ℤ}
  {r : Fin n → Fin m}
  {y : Fin n → ℝ}
-- given
  (h_tight : ∀ k : Fin n, ∑ j : Fin n, (A r[k] j : ℝ) * y[j] = (b r[k] : ℝ))
  (h_det : (A.submatrix r id).det = 1 ∨ (A.submatrix r id).det = -1) :
-- imply
  ∀ j : Fin n, ∃ z : ℤ, y[j] = (z : ℝ) := by
-- proof
  set A₁ := A.submatrix r id
  set b₁ := b ∘ r
  have h_unit : IsUnit A₁.det :=
    h_det.elim (fun h => by simp [h]) (fun h => by simp [h])
  set z := A₁⁻¹.mulVec b₁
  have h_z : A₁.mulVec z = b₁ := by
    simp only [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A₁ h_unit, Matrix.one_mulVec]
  set A₁ℝ := A₁.map (Int.cast : ℤ → ℝ)
  have h_unit_real : IsUnit A₁ℝ := by
    rw [Matrix.isUnit_iff_isUnit_det]
    rw [show A₁ℝ.det = (Int.cast : ℤ → ℝ) A₁.det from (Int.cast_det A₁).symm]
    exact h_det.elim (fun h => by simp [h]) (fun h => by simp [h])
  have h_y_eq : A₁ℝ.mulVec y = fun k => (b₁ k : ℝ) := by
    funext k
    simp only [Matrix.mulVec, A₁ℝ, Matrix.map_apply, b₁, Function.comp]
    exact h_tight k
  have h_z_eq : A₁ℝ.mulVec (fun j => (z j : ℝ)) = fun k => (b₁ k : ℝ) := by
    funext k
    simp only [Matrix.mulVec, dotProduct, A₁ℝ, Matrix.map_apply]
    have h_k := congr_fun h_z k
    simp only [Matrix.mulVec, dotProduct] at h_k
    exact_mod_cast h_k
  have h_eq : y = fun j => (z j : ℝ) :=
    Matrix.mulVec_injective_of_isUnit h_unit_real (h_y_eq.trans h_z_eq.symm)
  intro j
  exact ⟨z j, congr_fun h_eq j⟩


-- created on 2026-10-23
-- updated on 2027-01-01
