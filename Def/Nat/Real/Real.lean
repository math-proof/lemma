module
public import Def.Nat.Real.Real.Nat
@[expose] public section


/-- Modified Bessel function of the first kind `I_m(x)` as the `tsum` series
over `k` of the kth term (concept `jis_sem_78bf9131cc4a7a0691426bd9`,
clause `definition`; source statements `jis_3a038c4cc84dc07fe8919282`,
`jis_7cc9c1f18e5df469ed601556`, `jis_e0a513b24ce72583486f4f92`,
`jis_f7e9efe0d7b39afbda3962c6`). -/
noncomputable def Nat.modifiedBesselI (m : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, Nat.modifiedBesselI_term m k x
