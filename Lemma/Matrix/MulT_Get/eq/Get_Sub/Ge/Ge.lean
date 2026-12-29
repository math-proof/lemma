import Initialize.Tactic.Attr.Basic
import Def.FunctionFin_Real.Matrix_Fin_Real
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Lemma.Matrix.MulT_Rotary.eq.RotarySub
import Mathlib.Logic.Equiv.Fin.Basic
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
open Fin Matrix Real
open scoped Matrix


@[path]
private lemma main
  {n «d^{\color{magenta} r}» «d^{\color{magenta} c}» : ℕ}
  {«τ^{\color{magenta} r}» : Fin «d^{\color{magenta} r}» → ℝ}
  {«τ^{\color{magenta} c}» : Fin «d^{\color{magenta} c}» → ℝ}
  {i' j' i j : Fin n}
-- given
  (hi : i ≥ i')
  (hj : j ≥ j') :
-- imply
  let R (i j : Fin n) :=
    (Fin.append ((i : ℝ) • «τ^{\color{magenta} r}»)
      ((j : ℝ) • «τ^{\color{magenta} c}»)).rotary
  R[i'][j']ᵀ * R[i][j] = R[i - i'][j - j'] := by
-- proof
  intro R
  let «θ^{\color{magenta} r}» : ℝ ^ (n × «d^{\color{magenta} r}») :=
    [a < n] ((a : ℝ) • «τ^{\color{magenta} r}»)
  let «θ^{\color{magenta} c}» : ℝ ^ (n × «d^{\color{magenta} c}») :=
    [b < n] ((b : ℝ) • «τ^{\color{magenta} c}»)
  let φ (a b : Fin n) : Fin («d^{\color{magenta} r}» + «d^{\color{magenta} c}») → ℝ :=
    Fin.append «θ^{\color{magenta} r}»[a] «θ^{\color{magenta} c}»[b]
  have hrow_r : «θ^{\color{magenta} r}»[i] - «θ^{\color{magenta} r}»[i'] =
      «θ^{\color{magenta} r}»[i - i'] := by
    funext a
    have hval : ((i - i' : Fin n) : ℕ) = (i : ℕ) - (i' : ℕ) := Fin.sub_val_of_le hi
    simp only [show «θ^{\color{magenta} r}» = [k < n] ((k : ℝ) • «τ^{\color{magenta} r}») from rfl]
    change (i : ℝ) • «τ^{\color{magenta} r}» a - (i' : ℝ) • «τ^{\color{magenta} r}» a =
      ((i - i' : Fin n) : ℝ) • «τ^{\color{magenta} r}» a
    simp only [smul_eq_mul, hval, Nat.cast_sub hi]
    ring
  have hrow_c : «θ^{\color{magenta} c}»[j] - «θ^{\color{magenta} c}»[j'] =
      «θ^{\color{magenta} c}»[j - j'] := by
    funext a
    have hval : ((j - j' : Fin n) : ℕ) = (j : ℕ) - (j' : ℕ) := Fin.sub_val_of_le hj
    simp only [show «θ^{\color{magenta} c}» = [k < n] ((k : ℝ) • «τ^{\color{magenta} c}») from rfl]
    change (j : ℝ) • «τ^{\color{magenta} c}» a - (j' : ℝ) • «τ^{\color{magenta} c}» a =
      ((j - j' : Fin n) : ℝ) • «τ^{\color{magenta} c}» a
    simp only [smul_eq_mul, hval, Nat.cast_sub hj]
    ring
  have hφ : φ i j - φ i' j' =
      Fin.append «θ^{\color{magenta} r}»[i - i'] «θ^{\color{magenta} c}»[j - j'] := by
    rw [← hrow_r, ← hrow_c]
    funext k
    refine Fin.addCases (fun a => ?_) (fun a => ?_) k <;>
      simp only [φ, Fin.append_left, Fin.append_right, Pi.sub_apply]
  change R[i'][j']ᵀ * R[i][j] = R[i - i'][j - j']
  have hR (a b : Fin n) : R[a][b] = (φ a b).rotary := rfl
  rw [hR, hR, hR, MulT_Rotary.eq.RotarySub, hφ]


-- created on 2023-09-16
-- updated on 2026-12-12
