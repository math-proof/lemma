import Initialize.Tactic.Attr.Basic
import Def.FunctionFin_Real.Matrix_Fin_Real
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Lemma.Matrix.MulT_Rotary.eq.RotarySub
import Mathlib.Logic.Equiv.Fin.Basic
open Matrix Real
open scoped Matrix


@[path]
private lemma main
  {n «d^{\color{magenta} r}» «d^{\color{magenta} c}» «d^{\color{magenta} z}» : ℕ}
  {«τ^{\color{magenta} r}» : Fin «d^{\color{magenta} r}» → ℝ}
  {«τ^{\color{magenta} c}» : Fin «d^{\color{magenta} c}» → ℝ}
  {«τ^{\color{magenta} z}» : Fin «d^{\color{magenta} z}» → ℝ}
  {i' j' k' i j k : Fin n}
-- given
  (hi : i ≥ i')
  (hj : j ≥ j')
  (hk : k ≥ k') :
-- imply
  let R (i j k : Fin n) :=
    (Fin.append (Fin.append ((i : ℝ) • «τ^{\color{magenta} r}»)
      ((j : ℝ) • «τ^{\color{magenta} c}»)) ((k : ℝ) • «τ^{\color{magenta} z}»)).rotary
  R[i'][j'][k']ᵀ * R[i][j][k] = R[i - i'][j - j'][k - k'] := by
-- proof
  intro R
  let φ (a b c : Fin n) :=
    Fin.append (Fin.append ((a : ℝ) • «τ^{\color{magenta} r}»)
      ((b : ℝ) • «τ^{\color{magenta} c}»)) ((c : ℝ) • «τ^{\color{magenta} z}»)
  have h_axis {d : ℕ} {a b : Fin n} (h : a ≥ b) (τ : Fin d → ℝ) :
    (a : ℝ) • τ - (b : ℝ) • τ = ((a - b : Fin n) : ℝ) • τ := by
    rw [Fin.sub_val_of_le h, Nat.cast_sub h, sub_smul]
  have hφ : φ i j k - φ i' j' k' = φ (i - i') (j - j') (k - k') := by
    funext q
    refine Fin.addCases (fun a => ?_) (fun a => ?_) q
    ·
      refine Fin.addCases (fun b => ?_) (fun b => ?_) a
      ·
        simpa only [φ, Fin.append_left, Fin.append_right, Pi.sub_apply] using
          congrFun (h_axis hi «τ^{\color{magenta} r}») b
      ·
        simpa only [φ, Fin.append_left, Fin.append_right, Pi.sub_apply] using
          congrFun (h_axis hj «τ^{\color{magenta} c}») b
    ·
      simpa only [φ, Fin.append_left, Fin.append_right, Pi.sub_apply] using
        congrFun (h_axis hk «τ^{\color{magenta} z}») a
  change (φ i' j' k').rotaryᵀ * (φ i j k).rotary = (φ (i - i') (j - j') (k - k')).rotary
  rw [MulT_Rotary.eq.RotarySub, hφ]


-- created on 2023-09-16
-- updated on 2026-12-12
