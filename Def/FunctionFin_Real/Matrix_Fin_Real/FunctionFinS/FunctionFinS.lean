module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
@[expose] public section


namespace Function

/--
Half-split or adjacent-pair plane rotation.

`u t` and `v t` are the two coordinates of plane `t`. Entry `(u t, u t)` is `cos (θ t)`,
`(u t, v t)` is `-sin (θ t)`, `(v t, u t)` is `sin (θ t)`, and `(v t, v t)` is `cos (θ t)`.
-/
noncomputable def rotaryOn {d : ℕ} (θ : Fin d → ℝ) (u v : Fin d → Fin (d + d)) :
  Matrix (Fin (d + d)) (Fin (d + d)) ℝ :=
  Matrix.of fun i j =>
    ∑ t : Fin d, (
      (if i = u t ∧ j = u t then Real.cos (θ t) else 0) +
      (if i = u t ∧ j = v t then -Real.sin (θ t) else 0) +
      (if i = v t ∧ j = u t then Real.sin (θ t) else 0) +
      (if i = v t ∧ j = v t then Real.cos (θ t) else 0))

end Function
