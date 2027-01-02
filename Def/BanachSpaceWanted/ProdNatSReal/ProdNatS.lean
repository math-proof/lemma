module
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
@[expose] public section
open scoped ComplexConjugate ZeroAtInfty


/-- Indicator of a singleton in `C₀(ℕ × ℕ, ℝ)`. -/
noncomputable def FunctionalAnalysis.BanachSpaceWanted.ks_ind (p : ℕ × ℕ) : C₀(ℕ × ℕ, ℝ) :=
  ZeroAtInftyContinuousMap.mk
    ⟨Set.indicator {p} (fun _ => (1 : ℝ)), continuous_of_discreteTopology⟩ (by
    rw [Filter.cocompact_eq_cofinite]
    have hev : ∀ᶠ q : ℕ × ℕ in Filter.cofinite,
        (0 : ℝ) = Set.indicator ({p} : Set (ℕ × ℕ)) (fun _ => (1 : ℝ)) q := by
      rw [Filter.eventually_cofinite]
      apply Set.Finite.subset (Finset.finite_toSet {p})
      intro q hq
      simp only [Set.mem_ofPred_eq] at hq
      rw [Finset.mem_coe, Finset.mem_singleton]
      by_contra hcon
      have hmem : q ∉ ({p} : Set (ℕ × ℕ)) := by
        simpa only [Set.mem_singleton_iff] using hcon
      have h0q : Set.indicator ({p} : Set (ℕ × ℕ)) (fun _ => (1 : ℝ)) q = 0 :=
        Set.indicator_of_notMem hmem _
      exact hq h0q.symm
    exact Filter.Tendsto.congr' hev tendsto_const_nhds)
