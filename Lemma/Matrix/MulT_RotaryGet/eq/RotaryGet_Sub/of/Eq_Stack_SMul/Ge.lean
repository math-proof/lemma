import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Lemma.Matrix.MulT_Rotary.eq.RotarySub
import Lemma.Nat.CoeSub.eq.SubCoeS.of.Ge
import Lemma.Nat.ValSub.eq.SubValS.of.Ge
open Fin Matrix Nat Real


/--
For a linear angle schedule \(\theta_i = i \tau\), transposing the rotation at index
\(t\) and multiplying by the one at index \(k\) rotates by the relative position:
\((R(\theta_t))^{\mathsf{T}} R(\theta_k) = R(\theta_{k - t})\) whenever \(k \ge t\).
See also the interleaved counterpart `Matrix.MulT_Rotary'Get.eq.Rotary'Get_Sub.of.Eq_Stack_SMul.Ge`.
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
  θ[t].rotaryᵀ * θ[k].rotary = θ[k - t].rotary := by
-- proof
  apply Eq.trans (MulT_Rotary.eq.RotarySub θ[t] θ[k])
  congr 1
  have hθ' : ∀ i : Fin n, θ[i] = (i : ℝ) • τ := by
    intro i
    rw [hθ]
    rfl
  simp only [hθ', ← sub_smul]
  rw [ValSub.eq.SubValS.of.Ge h, CoeSub.eq.SubCoeS.of.Ge (Z := ℝ) h]


-- created on 2026-11-28
-- updated on 2026-12-11
