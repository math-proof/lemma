import Lemma.Tensor.HeadDataSum.eq.SumData
import Lemma.Tensor.XEq.is.XEqDataS
import Lemma.Vector.XEqDivS_Sum.of.XEq.NotInfinitesimalSum.Ge_0
open Hyperreal Tensor Vector


@[path]
private lemma main
  {x y : Tensor ℝ* [n]}
-- given
  (h_pos : x ≥ 0)
  (h_not_sum : ¬(x.data.sum → 0))
  (h : y ≈ x) :
-- imply
  let den_x : Tensor ℝ* [] := x.sum 0
  let den_y : Tensor ℝ* [] := y.sum 0
  y / den_y ≈ x / den_x := by
-- proof
  intro den_x den_y
  apply XEq.of.XEqDataS
  have h_pos_data : x.data ≥ 0 := h_pos
  have h_vec := XEqDivS_Sum.of.XEq.NotInfinitesimalSum.Ge_0 h_pos_data h_not_sum (XEqDataS.of.XEq h)
  have h_den_y : den_y = y.sum 0 := rfl
  have h_den_x : den_x = x.sum 0 := rfl
  have h_sum_scalar_y : den_y.data[0] = y.data.sum := calc
    _ = den_y.data.head := by
      erw [Head.eq.Get_0.fin]
      simp [GetElem.getElem]
    _ = (y.sum 0).data.head := by rw [h_den_y]
    _ = y.data.sum := HeadDataSum.eq.SumData y
  have h_sum_scalar_x : den_x.data[0] = x.data.sum := calc
    _ = den_x.data.head := by
      erw [Head.eq.Get_0.fin]
      simp [GetElem.getElem]
    _ = (x.sum 0).data.head := by rw [h_den_x]
    _ = x.data.sum := HeadDataSum.eq.SumData x
  have hy : (y / den_y).data = y.data / y.data.sum := by
    simp only [HDiv.hDiv]
    rw [h_sum_scalar_y]
  have hx : (x / den_x).data = x.data / x.data.sum := by
    simp only [HDiv.hDiv]
    rw [h_sum_scalar_x]
  rwa [hy, hx]

@[path]
private lemma ndarray
  {x y : NDArray ℝ* [n]}
-- given
  (h_pos : x ≥ 0)
  (h_not_sum : ¬(x.data.sum → 0))
  (h : y ≈ x) :
-- imply
  let den_x : NDArray ℝ* [] := x.sum 0
  let den_y : NDArray ℝ* [] := y.sum 0
  y / den_y ≈ x / den_x := by
-- proof
  intro den_x den_y
  have h_pos_data : x.data ≥ 0 := h_pos
  have h_sum : y.data.sum ≈ x.data.sum := by
    apply XEqSumS.of.XEq.OrAll_NotInfinite.fun
    · exact Or.inr (Or.inl h_pos_data)
    · exact XEqDataS.of.XEq.ndarray h
  have h_not_sum_y := NotInfinitesimal.of.NotInfinitesimal.XEq h_sum h_not_sum
  have h_data := XEqDataS.of.XEq.ndarray h
  have h_den_y : den_y.data ⟨0, by simp⟩ = y.data.sum := by
    change (y.sum 0).data ⟨0, by simp⟩ = y.data.sum
    rw [HeadDataSum.eq.SumData.ndarray y]
    simp only [Function.sum, finsum_eq_sum_of_fintype, Nat.mul_one, Fin.sum_univ_def, List.sum_ofFn]
  have h_den_x : den_x.data ⟨0, by simp⟩ = x.data.sum := by
    change (x.sum 0).data ⟨0, by simp⟩ = x.data.sum
    rw [HeadDataSum.eq.SumData.ndarray x]
    simp only [Function.sum, finsum_eq_sum_of_fintype, Nat.mul_one, Fin.sum_univ_def, List.sum_ofFn]
  apply XEq.of.XEqDataS.ndarray
  intro i
  have h_i := h_data i
  simp only [HDiv.hDiv, h_den_y, h_den_x]
  if hi : y.data i → 0 then
    have hi' := Infinitesimal.of.Infinitesimal.XEq h_i hi
    apply XEq.of.OrAndS
    left
    constructor
    · apply InfinitesimalDiv.of.Infinitesimal.NotInfinitesimal hi h_not_sum_y
    · apply InfinitesimalDiv.of.Infinitesimal.NotInfinitesimal hi' h_not_sum
  else
    apply XEqDivS.of.XEq.XEq.NotInfinitesimal h_not_sum h_i h_sum


-- created on 2026-07-25
-- updated on 2026-12-15
