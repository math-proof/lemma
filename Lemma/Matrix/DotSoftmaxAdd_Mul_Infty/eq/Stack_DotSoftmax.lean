import Def.LinearAlgebra.Matrix.BandPart
import Def.Analysis.Matrix.Softmax
import Initialize.Tactic.Attr.Basic
import Instance.LinearAlgebra.Matrix.Div
import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Lemma.Hyperreal.NotInfinite
import Lemma.Hyperreal.OfRealExp.eq.ExpOfReal
import Lemma.Hyperreal.InfiniteNeg.is.XEqExp_0
import Lemma.Hyperreal.InfinitePos.is.InfiniteNegSub
import Lemma.Hyperreal.InfinitePosInfty
import Lemma.Hyperreal.NeInfty0
import Lemma.Hyperreal.XEq.of.Eq
import Lemma.Hyperreal.XEqSumS.of.All_XEq.OrAll_NotInfinite
import Lemma.Hyperreal.XEqDivS.of.XEq.XEq.NotInfinitesimal
import Lemma.Hyperreal.XEqMulS.of.XEq.XEq.Imp_XEqInvS.Imp_XEqInvS
import Syntax.LinearAlgebra.Matrix.Ones
import Syntax.LinearAlgebra.Matrix.Pow
open Matrix Hyperreal
open scoped Matrix
set_option maxHeartbeats 800000


private lemma exp_neg_infty
-- given
  (r : ℝ) :
-- imply
  Exp.exp ((r : ℝ*) + -(∞)) ≈ 0 := by
-- proof
  have hneg : ((r : ℝ) - ∞) → -∞ :=
    (InfinitePos.is.InfiniteNegSub ∞ r).mp InfinitePosInfty
  have hexp : Exp.exp ((r : ℝ) - ∞) ≈ 0 := by
    simpa [Exp.exp] using (InfiniteNeg.is.XEqExp_0 ((r : ℝ) - ∞)).mp hneg
  have hsub : (r : ℝ*) + -(∞) = (r : ℝ) - ∞ := by
    simp [sub_eq_add_neg]
  rwa [hsub]

private lemma mask_eq
  {n : ℕ} [NeZero (l : ℕ)] [NeZero (u : ℕ)]
-- given
  (i j : Fin n) :
-- imply
  (((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1)) i j - 1) * ∞ =
    if decide (-((l - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
        (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ)) then
      (0 : ℝ*)
    else
      -(∞) := by
-- proof
  dsimp only [Matrix.band_part, Matrix.of_apply]
  split
  ·
    rename_i hcond
    have hdec :
      decide (-((l - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
          (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ)) = true := by
      apply decide_eq_true
      exact ⟨hcond.1, hcond.2.1⟩
    rw [hdec]
    simp
  ·
    rename_i hcond
    have hdec :
      decide (-((l - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
          (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ)) = false := by
      apply decide_eq_false
      intro hc
      exact hcond ⟨hc.1, hc.2, one_dvd _⟩
    rw [hdec]
    simp [sub_eq_add_neg]

/--
The softmax of `A + (Ξ - 1) * ∞`, multiplied by `V`, is infinitesimally close to
the masked softmax average of `V`:

\[
\left(\mathrm{softmax}(A + (\Xi - 1)\infty)\,V\right)_{ia}
\approx
\sum_j \frac{\mathbb{1}_{\mathrm{band}}(i,j)\,e^{A_{ij}}}
  {\sum_{j'} \mathbb{1}_{\mathrm{band}}(i,j')\,e^{A_{ij'}}}\,V_{ja}.
\]
-/
@[path]
private lemma main
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n d_z : ℕ}
-- given
  (A : ℝ ^ [n, n])
  (V : ℝ ^ [n, d_z]) :
-- imply
  let Ξ := (𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1)
  ∀ i a,
    (((Matrix.of fun (p : Fin n) (q : Fin n) => (A p q : ℝ*)) + (Ξ - 1) * ∞).softmax *
        Matrix.of fun (p : Fin n) (q : Fin d_z) => (V p q : ℝ*)) i a ≈
      ↑(∑ j : Fin n,
        (if decide (-((l - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
              (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ)) then
            Real.exp (A i j)
          else 0) /
        (∑ j' : Fin n,
          if decide (-((l - 1 : ℕ) : ℤ) ≤ (j' : ℤ) - (i : ℤ) ∧
                (j' : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ)) then
              Real.exp (A i j')
            else 0) * V j a) := by
-- proof
  intro Ξ i a
  have hl : 0 < l := NeZero.pos l
  have hu : 0 < u := NeZero.pos u
  let raw : Fin n → ℝ := fun j => A i j
  let keep : Fin n → Bool := fun j =>
    decide (-((l - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
      (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ))
  let e : Fin n → ℝ := fun j => if keep j then Real.exp (raw j) else 0
  let D : ℝ := ∑ j, e j
  let S : ℝ* ^ [n, n] :=
    (Matrix.of fun (p : Fin n) (q : Fin n) => (A p q : ℝ*)) + (Ξ - 1) * ∞
  let V' : ℝ* ^ [n, d_z] := Matrix.of fun (p : Fin n) (q : Fin d_z) => (V p q : ℝ*)
  change (S.softmax * V') i a ≈
    ↑(∑ j : Fin n,
      (if keep j then Real.exp (A i j) else 0) /
      (∑ j' : Fin n, if keep j' then Real.exp (A i j') else 0) * V j a)
  have hS (j : Fin n) : S i j = ↑(raw j) + (Ξ i j - 1) * ∞ := by
    simp only [S, Matrix.add_apply, Matrix.sub_scalar_apply, Matrix.mul_scalar_apply, raw,
      Matrix.of_apply]
  have hmask (j : Fin n) : (Ξ i j - 1) * ∞ = if keep j then (0 : ℝ*) else -(∞) := by
    simp only [Ξ, keep]
    exact mask_eq (l := l) (u := u) i j
  have hexp (j : Fin n) : Exp.exp (S i j) ≈ ↑(e j) := by
    rw [hS j, hmask j]
    dsimp only [e]
    split_ifs with hkeep
    ·
      simp only [add_zero]
      exact XEq.of.Eq (by simpa [Exp.exp] using ExpOfReal.eq.OfRealExp (raw j))
    ·
      exact exp_neg_infty (raw j)
  have hdiag : keep i = true := by
    simp only [keep, decide_eq_true_iff]
    omega
  have hediag : e i = Real.exp (raw i) := by
    simp [e, hdiag]
  have hnn (j : Fin n) : 0 ≤ e j := by
    simp [e]
    split
    ·
      exact (Real.exp_pos _).le
    ·
      rfl
  have hpos : 0 < D := by
    exact lt_of_lt_of_le (hediag.symm ▸ Real.exp_pos _)
      (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i))
  have hsumexp : (∑ j : Fin n, Exp.exp (S i j)) ≈ ↑D := by
    have hnot (j : Fin n) := NotInfinite (e j)
    have hsum := XEqSumS.of.All_XEq.OrAll_NotInfinite (Or.inl hnot) hexp
    refine hsum.trans (XEq.of.Eq ?_)
    have hDe : (∑ j : Fin n, e j) = D := rfl
    rw [← hDe]
    exact (map_sum Hyperreal.coeRingHom.toRingHom (fun j : Fin n => e j) Finset.univ).symm
  have hden : ¬(0 < ArchimedeanClass.mk (D : ℝ*)) :=
    NotInfinitesimal.of.Ne_0 (ne_of_gt hpos)
  have hdiv (j : Fin n) :
    Exp.exp (S i j) / ∑ j' : Fin n, Exp.exp (S i j') ≈ ↑(e j) / ↑D :=
    XEqDivS.of.XEq.XEq.NotInfinitesimal hden (hexp j) hsumexp
  have hweight (j : Fin n) : ↑(e j) / ↑D = ↑(e j / D) := rfl
  have hprod (j : Fin n) :
    ↑(e j) / ↑D * (V j a : ℝ*) = ↑(e j / D * V j a) := by
    rw [hweight j]
    rfl
  have hV (j : Fin n) : V' j a = (V j a : ℝ*) := by
    simp only [V', Matrix.of_apply]
  have hmul (j : Fin n) :
    Exp.exp (S i j) / (∑ j' : Fin n, Exp.exp (S i j')) * V' j a ≈
      ↑(e j) / ↑D * (V j a : ℝ*) := by
    rw [hV j]
    apply XEqMulS.of.XEq.XEq.Imp_XEqInvS.Imp_XEqInvS
    ·
      intro hinf
      exact absurd hinf (NotInfinite (V j a))
    ·
      intro hinf
      exact absurd hinf (NotInfinite (e j / D))
    ·
      exact hdiv j
    ·
      exact XEq.of.Eq rfl
  have hsoft (j : Fin n) :
    (S.softmax 1) i j = Exp.exp (S i j) / ∑ j' : Fin n, Exp.exp (S i j') := by
    unfold Matrix.softmax
    rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
    rw [ite_eq_left (by decide : (1 : ℕ) = 1)]
    simp [Matrix.of_apply]
  have hmulM :
    (S.softmax 1 * V') i a =
      ∑ j : Fin n,
        Exp.exp (S i j) / (∑ j' : Fin n, Exp.exp (S i j')) * V' j a := by
    simp [Matrix.mul_apply, hsoft]
  have hnotB (j : Fin n) :
    ¬(ArchimedeanClass.mk (↑(e j) / ↑D * (V j a : ℝ*)) < 0) := by
    rw [hprod j]
    exact NotInfinite _
  rw [hmulM]
  refine (XEqSumS.of.All_XEq.OrAll_NotInfinite (Or.inl hnotB) hmul).trans (XEq.of.Eq ?_)
  have hsum_eq : (∑ j : Fin n, ↑(e j) / ↑D * (V j a : ℝ*)) =
      ↑(∑ j : Fin n, e j / D * V j a) := by
    simp_rw [hprod]
    exact (map_sum Hyperreal.coeRingHom.toRingHom
      (fun j : Fin n => e j / D * V j a) Finset.univ).symm
  simpa only [e, D, keep] using hsum_eq


-- created on 2026-11-29
