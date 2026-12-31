import Lemma.Matrix.XEqSoftmaxSub_Mul_InftyDiv_TSum₁.All_Any_Get
import Lemma.Hyperreal.XEqMulS.of.XEq.Imp_XEqInvS
import Lemma.Hyperreal.XEqSumS.of.All_XEq.OrAll_NotInfinite
import Lemma.Hyperreal.XEq.of.Eq
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
open Matrix Hyperreal
open scoped Matrix


/--
For a nonempty list of distinct positions, masking a row to those positions gives
the same weighted sum up to infinitesimals as gathering the scores and values
in list order and applying softmax to the gathered scores.
-/
@[path]
private lemma main
  [NeZero (m : ℕ)]
  {n : ℕ}
  {d : Fin m → Fin n}
-- given
  (h : d.Injective)
  (A : ℝ ^ (n × n))
  (i : Fin n)
  (v : Fin n → ℝ) :
-- imply
  let Ξ : Bool ^ (n × n) := [_ < n] [j < n] decide (j ∈ Finset.univ.image d)
  let S := ((A : ℝ* ^ (n × n)) + ((Ξ : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax
  ∑ j : Fin n, S[i][j] * (v[j] : ℝ*) ≈ ↑(∑ j : Fin m, (A[i] ∘ d).softmax j * v[d[j]]) := by
-- proof
  intro Ξ S
  let E : ℝ ^ (n × n) := A.exp ⊙ Ξ
  have hΞ (r : Fin n) : ∃ j : Fin n, Ξ[r][j] := by
    exact ⟨d[(0 : Fin m)], by simp [Ξ, GetElem.getElem]⟩
  have hS (j : Fin n) : S[i][j] ≈ ↑(E[i][j] / E[i].sum) := by
    have hbr :
      ((A : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (Ξ : ℝ* ^ (n × n))) * ∞) =
        ((A : ℝ* ^ (n × n)) + ((Ξ : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞) := by
      ext i j
      change (A : ℝ* ^ (n × n)) i j - ((𝟙[n, n] : ℝ* ^ (n × n)) - (Ξ : ℝ* ^ (n × n))) i j * ∞ =
        (A : ℝ* ^ (n × n)) i j + ((Ξ : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n))) i j * ∞
      simp only [Matrix.sub_apply, Matrix.of_apply, Nat.cast_one]
      ring
    have hh := XEqSoftmaxSub_Mul_InftyDiv_TSum₁.All_Any_Get (Ξ := Ξ) A hΞ i j
    rw [hbr] at hh
    exact hh
  have hE (j : Fin n) : E[i][j] = if j ∈ Finset.univ.image d then A[i][j].exp else 0 := by
    simp only [GetElem.getElem, E, Ξ, Matrix.hadamard_apply, Matrix.of_apply, Matrix.exp, Exp.exp]
    split <;> rename_i hj <;> simp only [hj, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero]
  simp only [GetElem.getElem] at hE
  have hsum : E[i].sum = (Exp.exp (A[i] ∘ d)).sum := by
    simp only [GetElem.getElem, Function.sum, finsum_eq_sum_of_fintype, hE, Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_image h.injOn
  have hmul (j : Fin n) : S[i][j] * (v[j] : ℝ*) ≈ ↑(E[i][j] / E[i].sum * v[j]) :=
    XEqMulS.of.XEq.Imp_XEqInvS (hS j) (fun h => absurd h (NotInfinite v[j]))
  refine (XEqSumS.of.All_XEq.OrAll_NotInfinite (Or.inl fun j : Fin n => NotInfinite (E[i][j] / E[i].sum * v[j])) hmul).trans (XEq.of.Eq ?_)
  refine (map_sum Hyperreal.coeRingHom.toRingHom (fun j : Fin n => E[i][j] / E[i].sum * v[j]) Finset.univ).symm.trans ?_
  simp only [GetElem.getElem] at hsum
  simp only [GetElem.getElem, hsum, hE, ite_div, zero_div, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  apply congrArg Hyperreal.coeRingHom.toRingHom
  exact Finset.sum_image h.injOn


-- created on 2026-12-25
