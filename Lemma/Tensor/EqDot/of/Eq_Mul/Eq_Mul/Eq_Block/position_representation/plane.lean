import Initialize.Tactic.Attr.Basic
import Def.FunctionFin_Real.Matrix_Fin_Real
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Lemma.Real.MulT_Rotary.eq.RotarySub
import Mathlib.Logic.Equiv.Fin.Basic
import Syntax.LinearAlgebra.Matrix.Notation
import Syntax.LinearAlgebra.Matrix.Pow
open Fin Matrix Real
open scoped Matrix


@[path]
private lemma main
  {n «d^{\color{magenta} r}» «d^{\color{magenta} c}» : ℕ}
  {«τ^{\color{magenta} r}» : Fin «d^{\color{magenta} r}» → ℝ}
  {«τ^{\color{magenta} c}» : Fin «d^{\color{magenta} c}» → ℝ}
  {«θ^{\color{magenta} r}» : ℝ ^ [n, «d^{\color{magenta} r}»]}
  {«θ^{\color{magenta} c}» : ℝ ^ [n, «d^{\color{magenta} c}»]}
  {i' j' i j : Fin n}
-- given
  (h₀ : «θ^{\color{magenta} r}» = [i < n] ((i : ℝ) • «τ^{\color{magenta} r}»))
  (h₁ : «θ^{\color{magenta} c}» = [j < n] ((j : ℝ) • «τ^{\color{magenta} c}»)) :
-- imply
  ((Fin.append «θ^{\color{magenta} r}»[i'] «θ^{\color{magenta} c}»[j']).rotary)ᵀ *
      (Fin.append «θ^{\color{magenta} r}»[i] «θ^{\color{magenta} c}»[j]).rotary =
    (Fin.append (((i : ℝ) - (i' : ℝ)) • «τ^{\color{magenta} r}»)
      (((j : ℝ) - (j' : ℝ)) • «τ^{\color{magenta} c}»)).rotary := by
-- proof
  let φ (a b : Fin n) : Fin («d^{\color{magenta} r}» + «d^{\color{magenta} c}») → ℝ :=
    Fin.append «θ^{\color{magenta} r}»[a] «θ^{\color{magenta} c}»[b]
  have hφ : φ i j - φ i' j' =
      Fin.append (((i : ℝ) - (i' : ℝ)) • «τ^{\color{magenta} r}»)
        (((j : ℝ) - (j' : ℝ)) • «τ^{\color{magenta} c}») := by
    funext k
    refine Fin.addCases (fun a => ?_) (fun a => ?_) k <;>
      simp only [φ, Fin.append_left, Fin.append_right, Pi.sub_apply]
    ·
      rw [h₀]
      change (i : ℝ) • «τ^{\color{magenta} r}» a - (i' : ℝ) • «τ^{\color{magenta} r}» a = _
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    ·
      rw [h₁]
      change (j : ℝ) • «τ^{\color{magenta} c}» a - (j' : ℝ) • «τ^{\color{magenta} c}» a = _
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  change ((φ i' j').rotary)ᵀ * (φ i j).rotary = _
  rw [MulT_Rotary.eq.RotarySub, hφ]


-- created on 2023-09-16
-- updated on 2026-12-12
