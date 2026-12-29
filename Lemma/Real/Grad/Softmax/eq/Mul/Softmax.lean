import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Lemma.Real.Grad.Sum_Exp.eq.Sum_Mul_Exp.of.All_DifferentiableAt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Real


/--
Gradient of softmax, component-wise (py: `Derivative[x](softmax(f(x)))` for a vector `x`).
Here `F[i] t` stands for the `i`-th logit `f(x)ᵢ` as a function of one coordinate `t = xₖ`
(the others fixed), so `deriv F[i] t = ∂ₖ fᵢ(x)`.  With \(s_i=\mathrm{softmax}(F)_i\):
\[
\frac{\partial}{\partial x_k}s_j=s_j\Big(\partial_k f_j-\sum_i s_i\,\partial_k f_i\Big).
\]
-/
@[path]
private lemma main
  {n : ℕ}
  {F : Fin n → ℝ → ℝ}
  {t : ℝ}
-- given
  (h : ∀ i : Fin n, DifferentiableAt ℝ F[i] t)
  (j : Fin n) :
-- imply
  deriv (fun t => (F[j] t).exp / ∑ i : Fin n, (F[i] t).exp) t =
    (F[j] t).exp / (∑ i : Fin n, (F[i] t).exp) * (deriv F[j] t - ∑ i : Fin n, (F[i] t).exp / (∑ i : Fin n, (F[i] t).exp) * deriv F[i] t) := by
-- proof
  have hS : 0 < ∑ i : Fin n, (F[i] t).exp := by
    apply Finset.sum_pos (fun i _ => Real.exp_pos _)
    exact ⟨j, Finset.mem_univ j⟩
  have hnum := (h j).hasDerivAt.exp
  have hden := Grad.Sum_Exp.eq.Sum_Mul_Exp.of.All_DifferentiableAt h
  have hq := HasDerivAt.fun_div hnum hden hS.ne'
  rw [hq.deriv]
  set S := ∑ i : Fin n, (F[i] t).exp with hSdef
  have h1 : ∑ i : Fin n, (F[i] t).exp / S * deriv F[i] t = (∑ i : Fin n, (F[i] t).exp * deriv F[i] t) / S := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  field_simp


-- created on 2023-03-18
-- updated on 2026-12-29
