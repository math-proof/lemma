import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.InnerProductSpace.KyFan

open InnerProductSpace.KyFanWanted


/--
[KyFan](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/InnerProductSpace/KyFan.lean)
-/
@[path]
private lemma ky_fan_eigenvalue_sum_le
-- given
  {n : ℕ}
  (A B : Matrix (Fin n) (Fin n) ℂ)
  (k : ℕ)
  (h₀ : A.IsHermitian)
  (h₁ : B.IsHermitian)
  (h₂ : k ≤ n) :
-- imply
  eigPrefSum ((Matrix.isSymmetric_toEuclideanLin_iff.mpr (h₀.add h₁)).eigenvalues
      finrank_euclideanSpace_fin) k h₂ ≤
    eigPrefSum ((Matrix.isSymmetric_toEuclideanLin_iff.mpr h₀).eigenvalues
      finrank_euclideanSpace_fin) k h₂ +
    eigPrefSum ((Matrix.isSymmetric_toEuclideanLin_iff.mpr h₁).eigenvalues
      finrank_euclideanSpace_fin) k h₂ := by
-- proof
  apply InnerProductSpace.KyFanWanted.ky_fan_eigenvalue_sum_le A B h₀ h₁ k h₂

-- created on 2026-10-10
-- updated on 2026-12-31
