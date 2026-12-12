module
public import Def.Analysis.InnerProductSpace.NeumannPolyaBenchmark
open TopologicalSpace EuclideanLaplacian Real


/--
[neumannPolyaEigenvalueBenchmark_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/InnerProductSpace/NeumannPolyaBenchmark.lean)
-/
@[path]
private lemma main
  {n j : ℕ}
  {Ω : Opens (EuclideanSpace ℝ (Fin n))} :
-- imply
  0 ≤ neumannPolyaEigenvalueBenchmark Ω j := by
-- proof
  unfold neumannPolyaEigenvalueBenchmark
  exact mul_nonneg
    (pow_nonneg (mul_nonneg (by norm_num) Real.pi_nonneg) 2)
    (Real.rpow_nonneg
      (div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (InnerProductSpace.DirichletSpectrum (n := n))
          (InnerProductSpace.DirichletSpectrum.domain_volume_nonneg_aux (Ω := Ω)))) _)

public alias EuclideanLaplacian.neumannPolyaEigenvalueBenchmark_nonneg := main

/-- The source's Neumann index `j + 2` has the same Weyl benchmark as the
Dirichlet index `j + 1`; in zero-based API indices this is `j + 1` versus `j`. -/
private lemma neumannPolyaEigenvalueBenchmark_succ_aux
  {n : ℕ}
-- given
  (Ω : Opens (EuclideanSpace ℝ (Fin n))) (j : ℕ) :
-- imply
  neumannPolyaEigenvalueBenchmark Ω (j + 1) =
    polyaEigenvalueBenchmark Ω j :=
-- proof
  rfl

public alias EuclideanLaplacian.neumannPolyaEigenvalueBenchmark_succ :=
  neumannPolyaEigenvalueBenchmark_succ_aux

attribute [simp] EuclideanLaplacian.neumannPolyaEigenvalueBenchmark_succ

/--
[neumannPolyaEigenvalueBenchmark_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/InnerProductSpace/NeumannPolyaBenchmark.lean)
-/
@[path]
private lemma neumannPolyaEigenvalueBenchmark_succ_eq
  {n j : ℕ}
  {Ω : Opens (EuclideanSpace ℝ (Fin n))} :
-- imply
  neumannPolyaEigenvalueBenchmark Ω (j + 1) =
    polyaEigenvalueBenchmark Ω j := by
-- proof
  apply EuclideanLaplacian.neumannPolyaEigenvalueBenchmark_succ Ω j


-- created on 2026-10-20
-- updated on 2026-10-26
