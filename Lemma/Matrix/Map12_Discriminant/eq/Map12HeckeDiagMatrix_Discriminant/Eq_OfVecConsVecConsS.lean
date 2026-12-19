import Mathlib
import Initialize.Tactic.Attr.Basic
import Syntax.LinearAlgebra.Matrix.Pow
import Theorem.ModularForm.HeckeOperator
open UpperHalfPlane Matrix MatrixGroups
open scoped ModularForm


private lemma slash_mapGL
-- given
  (k : ℤ) (f : ℍ → ℂ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
-- imply
  SlashAction.map k (Matrix.SpecialLinearGroup.mapGL ℝ γ) f = SlashAction.map k γ f := by
-- proof
  rfl

private lemma coe_mapGL_eq_map
-- given
  (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
-- imply
  ((Matrix.SpecialLinearGroup.mapGL ℝ γ : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
    ℝ ^ [2, 2])
    = (γ : ℤ ^ [2, 2]).map (algebraMap ℤ ℝ) := by
-- proof
  rfl

private lemma discriminant_slash_fricke_eq_discriminant_slash_heckeDiagMatrix
  [NeZero (p : ℕ)]
  {W : Matrix.GeneralLinearGroup (Fin 2) ℝ}
-- given
  (h : ((W : Matrix.GeneralLinearGroup (Fin 2) ℝ) : ℝ ^ [2, 2]) = Matrix.of (Matrix.vecCons (Matrix.vecCons 0 (Matrix.vecCons (-1) Matrix.vecEmpty)) (Matrix.vecCons (Matrix.vecCons (p : ℝ) (Matrix.vecCons 0 Matrix.vecEmpty)) Matrix.vecEmpty))) :
-- imply
  SlashAction.map (12 : ℤ) W ModularForm.discriminant = SlashAction.map (12 : ℤ) (ModularForm.heckeDiagMatrix p) ModularForm.discriminant := by
-- proof
  have hp : p ≠ 0 := NeZero.ne p
  have hS : ((Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S :
    Matrix.GeneralLinearGroup (Fin 2) ℝ) : ℝ ^ [2, 2]) = Matrix.of (Matrix.vecCons (Matrix.vecCons 0 (Matrix.vecCons (-1) Matrix.vecEmpty)) (Matrix.vecCons (Matrix.vecCons 1 (Matrix.vecCons 0 Matrix.vecEmpty)) Matrix.vecEmpty)) := by
    rw [coe_mapGL_eq_map, ModularGroup.coe_S]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hW1 : W = Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S * ModularForm.heckeDiagMatrix p := by
    apply Units.ext
    rw [Units.val_mul, hS, ModularForm.val_heckeDiagMatrix hp, h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hW1, SlashAction.slash_mul, slash_mapGL, ModularForm.discriminant_S_invariant]
/--
[ModularCurve_discriminant_slash_fricke_eq_discriminant_slash_heckeDiagMatrix](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_ModularCurve_discriminant_slash_fricke_eq_discriminant_slash_heckeDiagMatrix.lean)
-/
@[path]
private lemma main
  [NeZero (p : ℕ)]
  {W : Matrix.GeneralLinearGroup (Fin 2) ℝ}
-- given
  (h : ((W : Matrix.GeneralLinearGroup (Fin 2) ℝ) : ℝ ^ [2, 2]) = Matrix.of (Matrix.vecCons (Matrix.vecCons 0 (Matrix.vecCons (-1) Matrix.vecEmpty)) (Matrix.vecCons (Matrix.vecCons (p : ℝ) (Matrix.vecCons 0 Matrix.vecEmpty)) Matrix.vecEmpty))) :
-- imply
  SlashAction.map (12 : ℤ) W ModularForm.discriminant = SlashAction.map (12 : ℤ) (ModularForm.heckeDiagMatrix p) ModularForm.discriminant :=
-- proof
  discriminant_slash_fricke_eq_discriminant_slash_heckeDiagMatrix (W := W) h


-- created on 2026-10-23
