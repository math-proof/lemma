import Instance.Analysis.SpecialFunctions.Exponential
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Theorem.Analysis.SpecialFunctions.Exponential.Part2
import Def.Function.Function
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [NeZero (n : ℕ)]
-- given
  (x : Fin n → ℝ*)
  (i j : Fin n) :
-- imply
  x.softmax i ≤ x.softmax j ↔ x[i] ≤ x[j] := by
-- proof
  have h : 0 < (Exp.exp x).sum := by
    rw [Function.sum, finsum_eq_sum_of_fintype]
    apply Finset.sum_pos (fun k _ => x[k].exp_pos) Finset.univ_nonempty
  change x[i].exp / (Exp.exp x).sum ≤ x[j].exp / (Exp.exp x).sum ↔ _
  rw [div_le_div_iff_of_pos_right h, Hyperreal.exp_strictMono.le_iff_le]


-- created on 2026-12-23
