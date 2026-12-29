import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Lemma.Matrix.MulT_Rotary'.eq.Rotary'Sub
import Lemma.Nat.CoeSub.eq.SubCoeS.of.Ge
import Lemma.Nat.ValSub.eq.SubValS.of.Ge
import Def.FunctionFin_Real.Matrix_Fin_Real
open Fin Matrix Nat Real


/--
For a linear angle schedule \(\theta_i = i \tau\), transposing the interleaved rotation at index
\(t\) and multiplying by the one at index \(k\) rotates by the relative position:
\((R'(\theta_t))^{\mathsf{T}} R'(\theta_k) = R'(\theta_{k - t})\) whenever \(k \ge t\).
-/
@[path]
private lemma main
  {n d : ℕ}
  {τ : Fin d → ℝ}
  {θ : ℝ ^ (n × d)}
  {k t : Fin n}
-- given
  (h : k ≥ t)
  (hθ : θ = [i < n] ((i : ℝ) • τ)) :
-- imply
  θ[t].rotary'ᵀ * θ[k].rotary' = θ[k - t].rotary' := by
-- proof
  apply Eq.trans (MulT_Rotary'.eq.Rotary'Sub θ[t] θ[k])
  congr 1
  have hθ' : ∀ i : Fin n, θ[i] = (i : ℝ) • τ := by
    intro i
    rw [hθ]
    rfl
  simp only [hθ', ← sub_smul]
  rw [ValSub.eq.SubValS.of.Ge h, CoeSub.eq.SubCoeS.of.Ge (Z := ℝ) h]


-- created on 2026-11-28
-- updated on 2026-12-11
