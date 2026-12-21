module
public import Lemma.Measure.ArgsIndentedPropertyMeasurePiFun_ToMeasure.PMF.EqSum
public import Notation.Analysis.Real.Numbers
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open scoped ENNReal
open Classical Fin Finset MeasureTheory


/--
The cell masses of the empirical measure of finitely many sample points are the empirical
frequencies. For a measurable observable, the pushed-forward mass of a cell is the number of
samples in that cell divided by the sample size.
-/
@[path]
private lemma main
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
  {n : ℕ} {ω : Fin n → α} {φ : α → β} {a : β}
-- given
  (h₀ : Measurable φ) :
-- imply
  (((n : ℝ₊)⁻¹ • ∑ i : Fin n, Measure.dirac (@Function.eval (Fin n) (fun _ => α) i ω)).map φ) {a} =
    (countVec (fun i => φ (@Function.eval (Fin n) (fun _ => α) i ω)) a : ℝ₊) / n := by
-- proof
  have hsing : MeasurableSet ({a} : Set β) := measurableSet_singleton a
  rw [Measure.map_apply h₀ hsing, Measure.smul_apply, smul_eq_mul, Measure.coe_finsetSum]
  have hpre : MeasurableSet (φ ⁻¹' {a}) := h₀ hsing
  have hdirac : ∀ i : Fin n,
      Measure.dirac (@Function.eval (Fin n) (fun _ => α) i ω) (φ ⁻¹' {a}) =
      if φ (@Function.eval (Fin n) (fun _ => α) i ω) = a then 1 else 0 := by
    intro i
    rw [Measure.dirac_apply' (@Function.eval (Fin n) (fun _ => α) i ω) hpre]
    if h : φ (@Function.eval (Fin n) (fun _ => α) i ω) = a then
      rw [Set.indicator_of_mem (by simpa only [Set.mem_preimage, Set.mem_singleton_iff] using h),
        Pi.one_apply, ite_eq_left h]
    else
      rw [Set.indicator_of_notMem (by simpa only [Set.mem_preimage, Set.mem_singleton_iff] using h),
        ite_eq_right h]
  simp only [hdirac, countVec, Finset.sum_apply, ENNReal.div_eq_inv_mul]
  rw [Nat.cast_sum]
  refine congrArg (fun t => (n : ℝ₊)⁻¹ * t) (Finset.sum_congr rfl fun i _ => ?_)
  if h : φ (@Function.eval (Fin n) (fun _ => α) i ω) = a then
    simp [h]
    change φ (@Function.eval (Fin n) (fun _ => α) i ω) = a
    exact h
  else
    simp [h]
    change ¬φ (@Function.eval (Fin n) (fun _ => α) i ω) = a
    exact h


-- created on 2026-11-02
-- updated on 2026-12-20
