import Instance.Data.Fin.Dot
import Initialize.Tactic.Attr.Basic
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Def.Function.Function
import Instance.Analysis.SpecialFunctions.Exponential
open scoped BigOperators


@[path]
private lemma main
-- given
  (x y : Fin n → ℝ)
  (x' y' : ℝ) :
-- imply
  (x.exp.sum * x.softmax ⬝ᵥ y + x'.exp * y') / (x.exp.sum + x'.exp) =
    (x ++ ![x']).softmax ⬝ᵥ (y ++ ![y']) := by
-- proof
  have hnorm : x.exp.sum * x.softmax ⬝ᵥ y = x.exp ⬝ᵥ y := by
    change x.exp.sum * (∑ i : Fin n, x.exp[i] / x.exp.sum * y[i]) =
      ∑ i : Fin n, x.exp[i] * y[i]
    cases n with
    | zero => simp
    | succ n =>
      have hz : x.exp.sum ≠ 0 := by
        rw [Function.sum, finsum_eq_sum_of_fintype]
        apply ne_of_gt
        apply Finset.sum_pos
        ·
          intro i _
          apply Real.exp_pos
        · apply Finset.univ_nonempty
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      field_simp
  rw [hnorm]
  change ((∑ i : Fin n, x.exp[i] * y[i]) + x'.exp * y') / (x.exp.sum + x'.exp) =
    ∑ i : Fin (n + 1), (x ++ ![x']).exp[i] / (x ++ ![x']).exp.sum * (y ++ ![y'])[i]
  have hd : (x ++ ![x']).exp.sum = x.exp.sum + x'.exp := by
    simp only [Function.sum, finsum_eq_sum_of_fintype]
    rw [Fin.sum_univ_castSucc]
    simp only [Function.exp, HAppend.hAppend, Fin.append_right_eq_snoc, Matrix.cons_val_zero, Fin.snoc_castSucc, Fin.snoc_last]
    rfl
  rw [hd, Fin.sum_univ_castSucc]
  simp only [GetElem.fin, Function.exp, HAppend.hAppend, Fin.append_right_eq_snoc, Matrix.cons_val_zero, Fin.snoc_castSucc, Fin.snoc_last]
  rw [add_div, Finset.sum_div]
  congr 1
  ·
    apply Finset.sum_congr rfl
    intro i _
    ring
  ·
    change x'.exp * y' / (x.exp.sum + x'.exp) = x'.exp / (x.exp.sum + x'.exp) * y'
    ring


-- created on 2026-12-25
-- updated on 2026-12-27
