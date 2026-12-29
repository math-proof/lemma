import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Lemma.Nat.CoeSub.eq.SubCoeS.of.Ge
import Lemma.Nat.ValSub.eq.SubValS.of.Ge
open Fin Matrix Nat


/--
For a linear angle schedule \(\theta_i = i\tau\), the difference of the rows at
indices \(k\) and \(t\) is the row at the relative offset:

\[
\theta_k-\theta_t=\theta_{k-t}
\]

whenever \(k\ge t\).
-/
@[path]
private lemma main
  {θ : ℝ ^ (n × d)}
  {τ : Fin d → ℝ}
  {k t : Fin n}
-- given
  (h : k ≥ t)
  (hθ : θ = [i < n] ((i : ℝ) • τ)) :
-- imply
  θ[k] - θ[t] = θ[k - t] := by
-- proof
  have hθ' : ∀ i : Fin n, θ[i] = (i : ℝ) • τ := by
    intro i
    rw [hθ]
    rfl
  simp only [hθ', ← sub_smul]
  rw [ValSub.eq.SubValS.of.Ge h, CoeSub.eq.SubCoeS.of.Ge (Z := ℝ) h]


-- created on 2026-11-29
