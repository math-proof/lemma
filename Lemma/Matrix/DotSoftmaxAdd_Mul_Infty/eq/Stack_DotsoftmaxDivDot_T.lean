import Def.Data.Vector.Basic
import Def.LinearAlgebra.Matrix.Exp
import Instance.Data.Fin.Fun
import Instance.LinearAlgebra.Matrix.GetElem
import Instance.LinearAlgebra.Matrix.IsClose
import Lemma.Hyperreal.XEq.of.Eq
import Lemma.Matrix.DotSoftmaxAdd_Mul_Infty.eq.Stack_Dotsoftmax.of.Eq_Stack_Sub.Eq_Stack_Add
import Lemma.Vector.Sum_IteIn_Ico.eq.SumGetSlice
import Mathlib.Algebra.BigOperators.Field
import Syntax.Data.List
import Syntax.LinearAlgebra.Matrix.Notation
import Syntax.LinearAlgebra.Matrix.Pow
open Hyperreal Matrix Vector
open scoped Matrix
set_option maxHeartbeats 500000


private lemma ofFn_getElem
  {n : ℕ}
-- given
  (f : Fin n → ℝ)
  (k : Fin n) :
-- imply
  (List.Vector.ofFn f)[k] = f[k] := by
-- proof
  obtain ⟨k, hk⟩ := k
  simp [List.Vector.getElem_def, List.Vector.toList_ofFn, List.getElem_ofFn]

/--
Causal attention with band lower reach `l`: the logits `QKᵀ/√d` are masked by the band
`(l - 1, 0)` and the resulting softmax is applied to `V`. Entrywise this is the masked
softmax average over the window `[i + 1 - l, i + 1)`,

\[
\left(\mathrm{softmax}(QK^{\top}/\sqrt d + (\Xi - 1)\infty)\,V\right)_{ia}
\approx
\frac{\sum_{i+1-l \le j < i+1} e^{Q_i\cdot K_j/\sqrt d}\,V_{ja}}
{\sum_{i+1-l \le j' < i+1} e^{Q_i\cdot K_{j'}/\sqrt d}}.
\]
-/
@[path]
private lemma main
  [NeZero (l : ℕ)]
  {n d_z : ℕ}
-- given
  (Q K V : ℝ ^ [n, d_z]) :
-- imply
  let A : ℝ ^ [n, n] := Q * Kᵀ / √(d_z : ℝ)
  let Ξ := (𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) 0
  ∀ i a,
    (((A : ℝ* ^ [n, n]) + (Ξ - 1) * ∞).softmax *
        (V : ℝ* ^ [n, d_z])) i a ≈
      ↑((∑ j : Fin n,
          (if (i + 1 - l : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) < (i + 1 : ℕ) then
              A.exp i j
            else 0) * V j a) /
        (List.Vector.ofFn A.exp[i])[(i + 1 - l : ℕ):(i + 1 : ℕ)].sum) := by
-- proof
  intro A Ξ i a
  refine (DotSoftmaxAdd_Mul_Infty.eq.Stack_Dotsoftmax.of.Eq_Stack_Sub.Eq_Stack_Add
    (l := l) (u := 1) (β := fun i : Fin n => (i + 1 - l : ℕ))
    (ζ := fun i : Fin n => (i + 1 : ℕ)) rfl rfl A V i a).trans
    (XEq.of.Eq ?_)
  simp only [Matrix.exp, Exp.exp, decide_eq_true_eq, getElem_fin_fin_apply, div_mul_eq_mul_div,
    ← Finset.sum_div]
  have hslice :=
    Sum_IteIn_Ico.eq.SumGetSlice
      (List.Vector.ofFn A.exp[i])
      (i + 1 - l : ℕ) (i + 1 : ℕ)
  rw [← hslice]
  have hden :
    (∑ x : Fin n, if (i + 1 - l : ℕ) ≤ (x : ℕ) ∧ (x : ℕ) < (i + 1 : ℕ) then Real.exp (A i x) else 0) =
      ∑ k : Fin n, if ↑k ∈ Ico (i + 1 - l : ℕ) (i + 1 : ℕ) then
        (List.Vector.ofFn A.exp[i])[k] else 0 := by
    refine Finset.sum_congr (M := ℝ) rfl fun k _ => ?_
    exact ite_congr
      (propext (Set.mem_Ico (a := (i + 1 - l : ℕ)) (b := (i + 1 : ℕ)) (x := (k : ℕ))).symm)
      (fun _ => (ofFn_getElem A.exp[i] k).symm) (fun _ => rfl)
  rw [hden]


-- created on 2026-11-29
-- updated on 2026-11-30
