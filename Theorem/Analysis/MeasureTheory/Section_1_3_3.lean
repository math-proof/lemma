module
public import Theorem.Analysis.MeasureTheory.Section_1_3_2.Part9
public import Def.Analysis.MeasureTheory.Section_1_3_3


public section

theorem LowerUnsignedLebesgueIntegral.eq {d:ℕ} {f: EuclideanSpace' d → EReal} (hf : ∀ x, 0 ≤ f x) : LowerUnsignedLebesgueIntegral f =
  sSup { R | ∃ g: EuclideanSpace' d → EReal, ∃ hg: UnsignedSimpleFunction g, (AlmostAlways (fun x ↦ g x ≤ f x)) ∧ R = hg.integ} := by
  -- Both sides are suprema over sets of integrals of simple functions g bounded by f.
  -- LHS: pointwise everywhere g ≤ f; RHS: almost everywhere g ≤ f.
  -- Equality follows since the simple integral is invariant under modification on null sets.
  unfold LowerUnsignedLebesgueIntegral
  -- First, simplify the weird definition: ∀ x, g x ≤ f x ∧ R = hg.integ is equivalent to
  -- (∀ x, g x ≤ f x) ∧ R = hg.integ (since R = hg.integ is constant in x)
  congr 1
  ext R
  simp only [Set.mem_setOf_eq]
  constructor
  · intro ⟨g, hg, hcond⟩
    -- Extract the pointwise bound and the equality
    have hle : ∀ x, g x ≤ f x := fun x ↦ (hcond x).1
    have hReq : R = hg.integ := by
      -- hcond gives us R = hg.integ for any x, so pick any x
      -- EuclideanSpace' d is always nonempty
      haveI : Nonempty (EuclideanSpace' d) := inferInstance
      exact (hcond (Classical.arbitrary _)).2
    exact ⟨g, hg, AlmostAlways.ofAlways hle, hReq⟩
  · intro ⟨g, hg, hae, hReq⟩
    -- Need to find g' with g' ≤ f everywhere and same integral
    -- Let N = {x | g x > f x} be the null set where g exceeds f
    let N := {x | ¬(g x ≤ f x)}
    have hN_null : IsNull N := hae
    have hN_meas : LebesgueMeasurable N := IsNull.measurable hN_null
    -- Define g' = g * indicator(Nᶜ) = g where g ≤ f, 0 elsewhere
    let g' := fun x => g x * (EReal.indicator Nᶜ x)
    -- g' is a simple function (product of simple function with indicator of measurable set)
    obtain ⟨k, c, E, hcE, hg_eq⟩ := hg
    have hg'_eq : g' = ∑ i, c i • EReal.indicator (E i ∩ Nᶜ) := by
      funext x
      simp only [g', hg_eq, EReal.indicator, Real.EReal_fun]
      -- Use Finset.sum_fn to convert (∑ i, f i) x to ∑ i, f i x
      conv_lhs => rw [Finset.sum_fn]; simp only [Pi.smul_apply]
      conv_rhs => rw [Finset.sum_fn]; simp only [Pi.smul_apply]
      by_cases hx : x ∈ Nᶜ
      · -- x ∈ Nᶜ: multiply by 1, and E_i ∩ Nᶜ membership reduces to E_i membership
        rw [Set.indicator'_of_mem hx, EReal.coe_one, mul_one]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Real.EReal_fun]
        by_cases hEi : x ∈ E i
        · rw [Set.indicator'_of_mem hEi, Set.indicator'_of_mem (Set.mem_inter hEi hx)]
        · have hnotinter : x ∉ E i ∩ Nᶜ := fun h => hEi (Set.mem_of_mem_inter_left h)
          rw [Set.indicator'_of_notMem hEi, Set.indicator'_of_notMem hnotinter]
      · -- x ∉ Nᶜ: multiply by 0, and E_i ∩ Nᶜ is empty at x
        rw [Set.indicator'_of_notMem hx, EReal.coe_zero, mul_zero]
        symm
        apply Finset.sum_eq_zero
        intro i _
        have hnotinter : x ∉ E i ∩ Nᶜ := fun h => hx (Set.mem_of_mem_inter_right h)
        simp only [Real.EReal_fun, Set.indicator'_of_notMem hnotinter, EReal.coe_zero, smul_zero]
    have hm := fun i => LebesgueMeasurable.inter (hcE i).1 hN_meas.complement
    have hc := fun i => (hcE i).2
    have hg'_simple : UnsignedSimpleFunction g' :=
      ⟨k, c, fun i => E i ∩ Nᶜ, fun i => ⟨hm i, hc i⟩, hg'_eq⟩
    have hg : UnsignedSimpleFunction g := ⟨k, c, E, hcE, hg_eq⟩
    -- g' ≤ f everywhere
    have hg'_le_f : ∀ x, g' x ≤ f x := by
      intro x
      by_cases hx : x ∈ N
      · -- On N: g' x = g x * 0 = 0 ≤ f x (using hf)
        simp only [g', EReal.indicator, Real.EReal_fun]
        have hnotmem : x ∉ Nᶜ := by simp only [Set.mem_compl_iff, not_not]; exact hx
        rw [Set.indicator'_of_notMem hnotmem, EReal.coe_zero, mul_zero]
        exact hf x
      · -- On Nᶜ: g' x = g x * 1 = g x ≤ f x (by definition of N)
        simp only [N, Set.mem_setOf_eq] at hx
        push_neg at hx
        simp only [g', EReal.indicator, Real.EReal_fun]
        have hmem : x ∈ Nᶜ := by simp only [Set.mem_compl_iff, N, Set.mem_setOf_eq, hx, not_true_eq_false, not_false_eq_true]
        rw [Set.indicator'_of_mem hmem, EReal.coe_one, mul_one]
        exact hx
    -- Removing a null set leaves every term of the simple integral unchanged.
    have hinteg_eq : hg'_simple.integ = hg.integ := by
      rw [hg'_simple.integral_eq hm hc hg'_eq,
        hg.integral_eq (fun i => (hcE i).1) hc hg_eq]
      apply Finset.sum_congr rfl
      intro i _
      have hz : Lebesgue_measure (E i ∩ N) = 0 :=
        hN_null.subset Set.inter_subset_right
      have hu := Lebesgue_measure.union (hm i) ((hcE i).1.inter hN_meas)
        (by ext x; simp; tauto)
      rw [hz, add_zero, show (E i ∩ Nᶜ) ∪ (E i ∩ N) = E i by ext x; simp; tauto] at hu
      rw [hu]
    -- Now construct the witness
    use g', hg'_simple
    intro x
    constructor
    · exact hg'_le_f x
    · rw [hReq, ← hinteg_eq]

