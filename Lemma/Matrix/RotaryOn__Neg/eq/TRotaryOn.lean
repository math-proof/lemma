import Def.FunctionFin_Real.Matrix_Fin_Real
import Lemma.Fin.Sum_IteAnd
open Fin
open scoped Matrix


/-- Negating the angles transposes a rotary matrix on any coordinate pairing: \(R(-\theta) = R(\theta)^{\mathsf{T}}\). -/
@[path]
private lemma main
  {d : ℕ}
  {u v : Fin d → Fin (d + d)}
-- given
  (θ : Fin d → ℝ) :
-- imply
  (-θ).rotaryOn u v = (θ.rotaryOn u v)ᵀ := by
-- proof
  ext i j
  have hL :
    (-θ).rotaryOn u v i j =
      (∑ t : Fin d, if i = u[t] ∧ j = u[t] then θ[t].cos else 0) +
      (∑ t : Fin d, if i = u[t] ∧ j = v[t] then θ[t].sin else 0) +
      (∑ t : Fin d, if i = v[t] ∧ j = u[t] then -θ[t].sin else 0) +
      (∑ t : Fin d, if i = v[t] ∧ j = v[t] then θ[t].cos else 0) := by
    simp only [Function.rotaryOn, Matrix.of_apply, Pi.neg_apply, Finset.sum_add_distrib, Real.cos_neg,
      Real.sin_neg, neg_neg]
    rfl
  have hR :
    (θ.rotaryOn u v)ᵀ i j =
      (∑ t : Fin d, if j = u[t] ∧ i = u[t] then θ[t].cos else 0) +
      (∑ t : Fin d, if j = u[t] ∧ i = v[t] then -θ[t].sin else 0) +
      (∑ t : Fin d, if j = v[t] ∧ i = u[t] then θ[t].sin else 0) +
      (∑ t : Fin d, if j = v[t] ∧ i = v[t] then θ[t].cos else 0) := by
    simp only [Matrix.transpose_apply, Function.rotaryOn, Matrix.of_apply, Finset.sum_add_distrib]
    rfl
  rw [hL, hR]
  rw [Sum_IteAnd.fun (p := fun t => i = u[t]) (q := fun t => j = u[t]) (f := fun t => θ[t].cos)]
  rw [Sum_IteAnd.fun (p := fun t => i = u[t]) (q := fun t => j = v[t]) (f := fun t => θ[t].sin)]
  rw [Sum_IteAnd.fun (p := fun t => i = v[t]) (q := fun t => j = u[t]) (f := fun t => -θ[t].sin)]
  rw [Sum_IteAnd.fun (p := fun t => i = v[t]) (q := fun t => j = v[t]) (f := fun t => θ[t].cos)]
  ring


-- created on 2026-11-28
-- updated on 2026-12-10
