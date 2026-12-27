module
public import Theorem.Analysis.MeasureTheory.Section_1_3_3.Part2
public import Instance.Analysis.MeasureTheory.Section_1_3_4


public section

-- Helper: integral of the zero simple function is zero

lemma UnsignedSimpleFunction.integ_zero {d:ℕ} :
    let h_simple : UnsignedSimpleFunction (0 : EuclideanSpace' d → EReal) := by
      use 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i
      exact ⟨fun i => Fin.elim0 i, by funext x; simp [Finset.univ_eq_empty]⟩
    h_simple.integ = 0 := by
  -- Use integral_eq with k=0 to compute the integral
  have h_simple : UnsignedSimpleFunction (0 : EuclideanSpace' d → EReal) := by
    use 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i
    exact ⟨fun i => Fin.elim0 i, by funext x; simp [Finset.univ_eq_empty]⟩
  have heq : (0 : EuclideanSpace' d → EReal) = ∑ i : Fin 0, ((Fin.elim0 i : EReal) • (EReal.indicator (Fin.elim0 i : Set (EuclideanSpace' d)))) := by
    funext x; simp [Finset.univ_eq_empty]
  have hmes : ∀ i : Fin 0, LebesgueMeasurable (Fin.elim0 i : Set (EuclideanSpace' d)) := fun i => Fin.elim0 i
  have hnonneg : ∀ i : Fin 0, (Fin.elim0 i : EReal) ≥ 0 := fun i => Fin.elim0 i
  have h_integ := UnsignedSimpleFunction.integral_eq h_simple hmes hnonneg heq
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at h_integ
  exact h_integ

-- Helper: integral of unsigned measurable function is nonnegative
lemma UnsignedLebesgueIntegral.nonneg {d:ℕ} {f: EuclideanSpace' d → EReal} (hf: UnsignedMeasurable f) :
    0 ≤ UnsignedLebesgueIntegral f := by
  simp only [UnsignedLebesgueIntegral, LowerUnsignedLebesgueIntegral]
  apply le_csSup_of_le ⟨⊤, fun _ _ => le_top⟩ _ (le_refl 0)
  use 0
  have h_simple : UnsignedSimpleFunction (0 : EuclideanSpace' d → EReal) := by
    use 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i
    exact ⟨fun i => Fin.elim0 i, by funext x; simp [Finset.univ_eq_empty]⟩
  use h_simple; intro x
  constructor
  · simp only [Pi.zero_apply]; exact hf.1 x
  · have : h_simple.integ = 0 := UnsignedSimpleFunction.integ_zero
    rw [this]

theorem UnsignedLebesgueIntegral.eq_zero_aeZero {d : ℕ} {f : EuclideanSpace' d → EReal}
    (hf : UnsignedMeasurable f) : hf.integ = 0 ↔ AlmostAlways (fun x => f x = 0) := by
  change LowerUnsignedLebesgueIntegral f = 0 ↔ _
  constructor
  · intro hz
    have hall : AlmostAlways (fun x => ∀ n : ℕ, ¬ f x > ((1 / (n + 1 : ℝ) : ℝ) : EReal)) := by
      apply AlmostAlways.countable (P := fun (n : ℕ) x => ¬ f x > ((1 / (n + 1 : ℝ) : ℝ) : EReal))
      intro n
      let c : ℝ := 1 / (n + 1 : ℝ)
      have hc : 0 < c := by unfold c; positivity
      let S := {x | f x > (c : EReal)}
      have hm : ∀ t, LebesgueMeasurable {x | f x > t} := ((UnsignedMeasurable.TFAE hf.1).out 1 5).mp hf
      have hs : LebesgueMeasurable S := hm c
      have hi := UnsignedSimpleFunction.indicator hs
      have hle : LowerUnsignedLebesgueIntegral ((c : EReal) • (Real.toEReal ∘ S.indicator')) ≤
          LowerUnsignedLebesgueIntegral f := by
        unfold LowerUnsignedLebesgueIntegral
        apply sSup_le_sSup
        rintro R ⟨u, hu, h⟩
        refine ⟨u, hu, fun x => ⟨(h x).1.trans ?_, (h x).2⟩⟩
        by_cases hx : x ∈ S
        · simpa [Set.indicator'_of_mem hx] using (show (c : EReal) < f x from hx).le
        · simpa [Set.indicator'_of_notMem hx] using hf.1 x
      have him : UnsignedMeasurable (Real.toEReal ∘ S.indicator') :=
        ⟨fun x => by
          by_cases hx : x ∈ S
          · simp [Set.indicator'_of_mem hx]
          · simp [Set.indicator'_of_notMem hx],
          fun _ => _, fun _ => hi, fun _ => tendsto_const_nhds⟩
      rw [LowerUnsignedLebesgueIntegral.hom him hc.le, LowerUnsignedLebesgueIntegral.eq_simpleIntegral hi,
        UnsignedSimpleFunction.integral_indicator hs, hz] at hle
      unfold AlmostAlways
      simp only [not_not]
      change Lebesgue_outer_measure S = 0
      exact le_antisymm (le_of_not_gt fun hp => (EReal.mul_pos (EReal.coe_pos.mpr hc) hp).not_ge hle)
        (Lebesgue_outer_measure.nonneg _)
    apply hall.mp
    intro x hx
    refine le_antisymm (le_of_not_gt fun hp => ?_) (hf.1 x)
    obtain ⟨r, hr, hrf⟩ := EReal.exists_between_coe_real hp
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (EReal.coe_pos.mp hr)
    exact hx n ((EReal.coe_lt_coe hn).trans hrf)
  · intro heq
    have hzero : UnsignedSimpleFunction (0 : EuclideanSpace' d → EReal) :=
      ⟨0, Fin.elim0, Fin.elim0, (fun i => Fin.elim0 i), by simp⟩
    have hm : UnsignedMeasurable (0 : EuclideanSpace' d → EReal) :=
      ⟨fun _ => le_rfl, fun _ => 0, fun _ => hzero, fun _ => tendsto_const_nhds⟩
    have h := LowerUnsignedLebesgueIntegral.mono hf hm (heq.mp fun _ hx => hx.le)
    rw [LowerUnsignedLebesgueIntegral.eq_simpleIntegral hzero, UnsignedSimpleFunction.integ_zero] at h
    exact le_antisymm h (UnsignedLebesgueIntegral.nonneg hf)

