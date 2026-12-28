module
public import Def.Nat.Real.Real
public import Def.Analysis.SpecialFunctions.DickmanDeBruijnExistsUnique
@[expose] public section


/-- Order-zero specialization `I_0` (concept `jis_sem_78bf9131cc4a7a0691426bd9`,
clause `zero_order`; source statements `jis_3a038c4cc84dc07fe8919282`,
`jis_7cc9c1f18e5df469ed601556`, `jis_e0a513b24ce72583486f4f92`,
`jis_f7e9efe0d7b39afbda3962c6`). -/
noncomputable def Real.modifiedBesselI_zero (x : ℝ) : ℝ :=
  Nat.modifiedBesselI 0 x

/-- Order-one specialization `I_1` (concept `jis_sem_78bf9131cc4a7a0691426bd9`,
clause `one_order`; source statements `jis_3a038c4cc84dc07fe8919282`,
`jis_7cc9c1f18e5df469ed601556`, `jis_e0a513b24ce72583486f4f92`,
`jis_f7e9efe0d7b39afbda3962c6`). -/
noncomputable def Real.modifiedBesselI_one (x : ℝ) : ℝ :=
  Nat.modifiedBesselI 1 x

noncomputable def Real.dickRho (x : ℝ) : ℝ :=
  if x < 0 then 0 else dickApprox ⌈x⌉₊ x
