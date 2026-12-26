import Lemma.Vector.DotExpSubAppend.eq.AddMulSExpSub
import Lemma.Vector.SoftmaxSub.eq.Softmax
import Def.Function.Function
import Instance.Analysis.SpecialFunctions.Exponential
open Vector
open scoped BigOperators


@[path]
private lemma main
-- given
  (x y : Fin n → ℝ)
  (m s v : ℝ) :
-- imply
  let M := m ⊔ s
  let a := (m - M).exp * (x - m).exp.sum
  let b := (s - M).exp
  (a * x.softmax ⬝ᵥ y + b * v) / (a + b) =
    (x ++ ![s]).softmax ⬝ᵥ (y ++ ![v]) := by
-- proof
  dsimp only
  have hnorm : (x - m).exp.sum * x.softmax ⬝ᵥ y = (x - m).exp ⬝ᵥ y := by
    rw [← SoftmaxSub.eq.Softmax.fun x m]
    change (x - m).exp.sum * (∑ i : Fin n, (x - m).exp[i] / (x - m).exp.sum * y[i]) =
      ∑ i : Fin n, (x - m).exp[i] * y[i]
    cases n with
    | zero => simp
    | succ n =>
      have hz : (x - m).exp.sum ≠ 0 := by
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
  rw [_root_.mul_assoc, hnorm]
  suffices h : ((m - m ⊔ s).exp * (x - m).exp ⬝ᵥ y + (s - m ⊔ s).exp * v) / ((m - m ⊔ s).exp * (x - m).exp.sum + (s - m ⊔ s).exp) =
      (x ++ ![s]).exp ⬝ᵥ (y ++ ![v]) / (x ++ ![s]).exp.sum by
    rw [h]
    change (∑ i : Fin (n + 1), (x ++ ![s]).exp[i] * (y ++ ![v])[i]) / (x ++ ![s]).exp.sum =
      ∑ i : Fin (n + 1), (x ++ ![s]).exp[i] / (x ++ ![s]).exp.sum * (y ++ ![v])[i]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [Function.sum, finsum_eq_sum_of_fintype]
  have hrec := DotExpSubAppend.eq.AddMulSExpSub x y m s v
  dsimp only at hrec
  change (∑ i : Fin (n + 1), (x ++ ![s] - m ⊔ s).exp[i] * (y ++ ![v])[i]) =
    (m - m ⊔ s).exp * (∑ i : Fin n, (x - m).exp[i] * y[i]) + (s - m ⊔ s).exp * v at hrec
  change ((m - m ⊔ s).exp * (∑ i : Fin n, (x - m).exp[i] * y[i]) + (s - m ⊔ s).exp * v) / ((m - m ⊔ s).exp * (∑ i : Fin n, (x - m).exp[i]) + (s - m ⊔ s).exp) = (∑ i : Fin (n + 1), (x ++ ![s]).exp[i] * (y ++ ![v])[i]) / (∑ i : Fin (n + 1), (x ++ ![s]).exp[i])
  rw [← hrec]
  have h := DotExpSubAppend.eq.AddMulSExpSub x (fun _ => 1) m s 1
  dsimp only at h
  have hc : ((fun _ : Fin n => (1 : ℝ)) ++ ![(1 : ℝ)]) = fun _ => 1 := by
    simp only [HAppend.hAppend, Fin.append_right_eq_snoc, Matrix.cons_val_zero]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  rw [hc] at h
  change (∑ i : Fin (n + 1), (x ++ ![s] - m ⊔ s).exp[i] * (1 : ℝ)) = (m - m ⊔ s).exp * (∑ i : Fin n, (x - m).exp[i] * (1 : ℝ)) + (s - m ⊔ s).exp * 1 at h
  simp only [GetElem.fin, mul_one] at h
  change (∑ i : Fin (n + 1), (x ++ ![s] - m ⊔ s).exp[i] * (y ++ ![v])[i]) / ((m - m ⊔ s).exp * (∑ i : Fin n, (x - m).exp[i]) + (s - m ⊔ s).exp) = (∑ i : Fin (n + 1), (x ++ ![s]).exp[i] * (y ++ ![v])[i]) / (∑ i : Fin (n + 1), (x ++ ![s]).exp[i])
  simp only [GetElem.fin]
  rw [← h]
  have hn : (∑ i : Fin (n + 1), (x ++ ![s] - m ⊔ s).exp[i] * (y ++ ![v])[i]) =
      ((max m s).exp)⁻¹ * (∑ i : Fin (n + 1), (x ++ ![s]).exp[i] * (y ++ ![v])[i]) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ((x ++ ![s])[i] - m ⊔ s).exp * (y ++ ![v])[i] = ((m ⊔ s).exp)⁻¹ * ((x ++ ![s])[i].exp * (y ++ ![v])[i])
    rw [Real.exp_sub]
    ring
  have hd : (∑ i : Fin (n + 1), (x ++ ![s] - m ⊔ s).exp[i]) =
      ((max m s).exp)⁻¹ * (∑ i : Fin (n + 1), (x ++ ![s]).exp[i]) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ((x ++ ![s])[i] - m ⊔ s).exp = ((m ⊔ s).exp)⁻¹ * (x ++ ![s])[i].exp
    rw [Real.exp_sub]
    ring
  simp only [GetElem.fin] at hn hd
  rw [hn, hd]
  apply mul_div_mul_left _ _ (inv_ne_zero (Real.exp_ne_zero _))


-- created on 2026-12-25
