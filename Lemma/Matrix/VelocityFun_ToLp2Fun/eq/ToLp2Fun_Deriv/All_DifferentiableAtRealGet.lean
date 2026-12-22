import Mathlib.Analysis.Calculus.Deriv.Prod
import Def.Geometry.Euclidean.Kinematics
import Initialize.Tactic.Attr.Basic
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Notation.Analysis.Real.Numbers
open scoped ENNReal


/--
Cartesian decomposition of velocity: if
\(\vec{r}(t)=\sum_i x_i(t)\,\hat{e}_i\), then
\(\vec{v}(t)=\sum_i \dot{x}_i(t)\,\hat{e}_i\).
-/
@[path]
private lemma main
  {d : ℕ}
  {x : Fin d → ℝ → ℝ}
  {t : ℝ}
-- given
  (h_diff : ∀ i : Fin d, DifferentiableAt ℝ x[i] t) :
-- imply
  velocity (fun s => WithLp.toLp 2 (fun i => x[i] s)) t =
    WithLp.toLp 2 (fun i => deriv x[i] t) := by
-- proof
  let e := (WithLp.linearEquiv (2 : ℝ₊) ℝ (Fin d → ℝ)).toContinuousLinearEquiv
  have hpi : HasDerivAt (fun s => fun i : Fin d => x[i] s)
    (fun i : Fin d => deriv x[i] t) t :=
    hasDerivAt_pi.2 fun i => (h_diff i).hasDerivAt
  have hpath :
    (fun s => WithLp.toLp 2 (fun i => x[i] s)) = fun s => e.symm (fun i => x[i] s) := by
    funext s
    rfl
  have htarget :
    WithLp.toLp 2 (fun i => deriv x[i] t) = e.symm (fun i => deriv x[i] t) := rfl
  have h := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
  simp only [velocity, hpath, htarget]
  exact h.deriv


-- created on 2026-09-28
-- updated on 2026-12-21
