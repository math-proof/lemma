module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Analysis.InnerProductSpace.DirichletSpectrum
open TopologicalSpace MeasureTheory EuclideanLaplacian


/--
[unitBallVolume_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/InnerProductSpace/DirichletSpectrum.lean)
-/
@[path]
private lemma main
  {n : ℕ} :
-- imply
  0 ≤ unitBallVolume n :=
-- proof
  measureReal_nonneg

/--
[domainVolume_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/InnerProductSpace/DirichletSpectrum.lean)
-/
@[path]
private lemma domain_volume_nonneg_aux
  {n : ℕ}
  {Ω : Opens (EuclideanSpace ℝ (Fin n))} :
-- imply
  0 ≤ domainVolume Ω :=
-- proof
  measureReal_nonneg

/--
[semiclassicalCountingCoefficient_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/InnerProductSpace/DirichletSpectrum.lean)
-/
@[path]
private lemma semiclassical_counting_coefficient_nonneg_aux
  {n : ℕ}
  {Ω : Opens (EuclideanSpace ℝ (Fin n))} :
-- imply
  0 ≤ semiclassicalCountingCoefficient Ω := by
-- proof
  unfold semiclassicalCountingCoefficient
  exact div_nonneg
    (mul_nonneg (main (n := n)) (domain_volume_nonneg_aux (Ω := Ω)))
    (pow_nonneg (mul_nonneg (by norm_num) Real.pi_nonneg) n)

/--
[polyaEigenvalueBenchmark_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/InnerProductSpace/DirichletSpectrum.lean)
-/
@[path]
private lemma polya_eigenvalue_benchmark_nonneg_aux
  {n : ℕ}
  {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {j : ℕ} :
-- imply
  0 ≤ polyaEigenvalueBenchmark Ω j := by
-- proof
  unfold polyaEigenvalueBenchmark
  exact mul_nonneg
    (pow_nonneg (mul_nonneg (by norm_num) Real.pi_nonneg) 2)
    (Real.rpow_nonneg
      (div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (main (n := n)) (domain_volume_nonneg_aux (Ω := Ω)))) _)


-- created on 2026-10-20
-- updated on 2026-12-05
