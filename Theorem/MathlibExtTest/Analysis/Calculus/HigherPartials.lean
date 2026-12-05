/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/Analysis/Calculus/HigherPartials.lean -/
module

public import Theorem.Analysis.Calculus.HigherPartials
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
open Real.Calculus.HigherPartials

public section

-- A continuous linear functional has the expected constant coordinate partial.
example {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv L i x = L (Pi.single i (1 : ℝ)) := by
  rw [partialDeriv_eq_fderiv_apply L i x L.differentiableAt]
  exact DFunLike.congr_fun L.hasFDerivAt.fderiv (Pi.single i (1 : ℝ))

-- Direct computation of the 1-after-0 mixed partial gives 2 * x 0.
example (x : Fin 2 → ℝ) :
    partialDeriv (partialDeriv (fun y : Fin 2 → ℝ => y 0 ^ 2 * y 1) 0) 1 x =
      2 * x 0 := by
  have hfirst :
      partialDeriv (fun y : Fin 2 → ℝ => y 0 ^ 2 * y 1) 0 =
        fun y => 2 * y 0 * y 1 := by
    funext y
    rw [partialDeriv_spec]
    have h := HasDerivAt.mul_const
      (HasDerivAt.pow ((hasDerivAt_id (𝕜 := ℝ) 0).const_add (y 0)) 2) (y 1)
    convert h.deriv using 1 <;> simp
  rw [hfirst, partialDeriv_spec]
  have h := HasDerivAt.const_mul (2 * x 0)
    ((hasDerivAt_id (𝕜 := ℝ) 0).const_add (x 1))
  convert h.deriv using 1 <;> simp

-- Clairaut's theorem turns the computed 1-after-0 order into the 0-after-1 order.
example (x : Fin 2 → ℝ) :
    partialDeriv (partialDeriv (fun y : Fin 2 → ℝ => y 0 ^ 2 * y 1) 1) 0 x =
      2 * x 0 := by
  let f (y : Fin 2 → ℝ) := y 0 ^ 2 * y 1
  have hf : ContDiff ℝ 2 f := by fun_prop
  change partialDeriv (partialDeriv f 1) 0 x = _
  rw [show partialDeriv (partialDeriv f 1) 0 x = partialDeriv (partialDeriv f 0) 1 x by
    rw [Real.Calculus.HigherPartials.partialDeriv_partialDeriv_eq_fderiv_fderiv f 1 0 x hf,
      Real.Calculus.HigherPartials.partialDeriv_partialDeriv_eq_fderiv_fderiv f 0 1 x hf]
    apply (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq]
  dsimp only [f]
  have hfirst :
      partialDeriv (fun y : Fin 2 → ℝ => y 0 ^ 2 * y 1) 0 =
        fun y => 2 * y 0 * y 1 := by
    funext y
    rw [partialDeriv_spec]
    have h := HasDerivAt.mul_const
      (HasDerivAt.pow ((hasDerivAt_id (𝕜 := ℝ) 0).const_add (y 0)) 2) (y 1)
    convert h.deriv using 1 <;> simp
  rw [hfirst, partialDeriv_spec]
  have h := HasDerivAt.const_mul (2 * x 0)
    ((hasDerivAt_id (𝕜 := ℝ) 0).const_add (x 1))
  convert h.deriv using 1 <;> simp

