import Lemma.Matrix.SoftmaxSub_MulSubGet1.eq.SoftmaxLogOdotExp_Add_SMul_Get1
import Lemma.Matrix.All_XEqDivS_SumGet.All_XEqGetS.All_GtSum_Get
import Lemma.Hyperreal.XEqExpAdd_NegInfty0
import Lemma.Hyperreal.OfRealExp.eq.ExpOfReal
import Lemma.Hyperreal.NotInfinitesimalSub.of.Infinitesimal.Ne_0
import Lemma.Hyperreal.XEq.of.InfinitesimalSub
import Def.Matrix.Function
import Instance.Coe.FunctionFin.FunctionFin1FunctionFin
import Instance.HDiv.MatrixFin.FunctionFin_FunctionFin1.MatrixFin
import Instance.Transpose.FunctionFin_Function.FunctionFin_Function
import Notation.Transpose
open Matrix Hyperreal
open scoped Matrix Transpose


/-- With a visible entry in every row, masked softmax agrees up to infinitesimals
with the visible exponentials divided by their row sums. -/
@[path]
private lemma main
  {n m : ℕ}
  {Ξ : Bool ^ (n × m)}
-- given
  (A : ℝ ^ (n × m))
  (h : ∀ i : Fin n, ∃ j : Fin m, Ξ[i][j]) :
-- imply
  let E : ℝ ^ (n × m) := A.exp ⊙ Ξ
  ((A : ℝ* ^ (n × m)) - ((𝟙[n, m] : ℝ* ^ (n × m)) - (Ξ : ℝ* ^ (n × m))) * ∞).softmax ≈
    E / (E.sum₁ : Fin 1 → Fin n → ℝ)ᵀ := by
-- proof
  intro E
  let δ : ℝ* := Exp.exp (-∞)
  let «ε» : ℝ* := δ / (1 - δ)
  let Eε : ℝ* ^ (n × m) :=
    (A : ℝ* ^ (n × m)).exp ⊙ ((Ξ : ℝ* ^ (n × m)) + «ε» • (𝟙[n, m] : ℝ* ^ (n × m)))
  have hm := SoftmaxSub_MulSubGet1.eq.SoftmaxLogOdotExp_Add_SMul_Get1 Ξ A
  dsimp only at hm
  rw [hm]
  have hδ : δ → 0 := by
    apply Infinitesimal.of.XEq_0
    simpa [δ] using XEqExpAdd_NegInfty0 (0 : ℝ)
  have hnegδ : (-δ) → 0 := InfinitesimalNeg.of.Infinitesimal hδ
  have h1δ : ¬(1 - δ) → 0 := by
    have hh := NotInfinitesimalSub.of.Infinitesimal.Ne_0 (x := -δ) (r := -1) hnegδ (by norm_num)
    simpa [sub_eq_add_neg, add_comm] using hh
  have hε : «ε» → 0 := by
    dsimp [«ε»]
    exact InfinitesimalDiv.of.Infinitesimal.NotInfinitesimal hδ h1δ
  have hEε (i : Fin n) (j : Fin m) : Eε i j ≈ ↑(E i j) := by
    apply XEq.of.InfinitesimalSub
    have hdiff : Eε i j - ↑(E i j) = (Exp.exp (A i j) : ℝ*) * «ε» := by
      cases hb : Ξ i j <;>
        simp [Eε, E, hb, Matrix.exp, Matrix.hadamard_apply, Matrix.of_apply, smul_eq_mul, OfRealExp.eq.ExpOfReal]
      all_goals ring
    rw [hdiff, mul_comm]
    apply InfinitesimalMul.of.Infinitesimal.NotInfinite hε
    apply NotInfinite.of.NeSt_0
    rw [ExpOfReal.eq.OfRealExp, Hyperreal.stdPart_coe]
    exact (Real.exp_pos (A i j)).ne'
  have hpos_all : ∀ i : Fin n, 0 < ∑ p, E i p := by
    intro i
    obtain ⟨q, hq⟩ := h i
    change Ξ i q = true at hq
    apply Finset.sum_pos' _ ⟨q, Finset.mem_univ q, _⟩
    ·
      intro p _
      simp only [E, Matrix.hadamard_apply, Matrix.of_apply, Matrix.exp, Exp.exp]
      cases Ξ i p <;> simp
      all_goals positivity
    · simp [E, Matrix.hadamard_apply, Matrix.of_apply, Matrix.exp, Exp.exp, hq, Real.exp_pos]
  have hδpos : 0 < δ := ExpPos.exp_pos _
  have hδlt : δ < 1 := by
    have hh : (-∞ : ℝ*) < 0 := ((InfiniteNeg.is.Infinite.Lt_0 (-∞)).mp (by simpa using Hyperreal.GtInfty0)).2
    simpa [δ, Exp.exp_zero] using ExpPos.exp_lt_exp.mpr hh
  have hεpos : 0 < «ε» := div_pos hδpos (by linarith)
  have hEεpos (i : Fin n) (j : Fin m) : 0 < Eε i j := by
    simp only [Eε, Matrix.exp, Matrix.hadamard_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    cases hb : Ξ i j <;> simp [ExpPos.exp_pos] <;> positivity
  have hexp (i : Fin n) (j : Fin m) : Exp.exp (Log.log (Eε i j)) = Eε i j := by
    have hh := LogPos.exp_log_eq_abs (hEεpos i j).ne'
    change Exp.exp (Log.log (Eε i j)) = |Eε i j| at hh
    simpa [abs_of_pos (hEεpos i j)] using hh
  intro i j
  change Eε.log.softmax i j ≈ _
  change Exp.exp (Log.log (Eε i j)) / (fun j => Exp.exp (Log.log (Eε i j))).sum ≈
    ↑(E i j / (E i).sum)
  rw [show (fun j => Exp.exp (Log.log (Eε i j))) = (fun j => Eε i j) from funext (hexp i)]
  rw [hexp i j]
  exact All_XEqDivS_SumGet.All_XEqGetS.All_GtSum_Get (E := E) (F := Eε) hpos_all hEε i j


-- created on 2026-12-23
-- updated on 2026-12-31
