module
public import Def.v1.Atlas.Buildings.code.CoxeterGroup.SevenFamilies.Part2
@[expose] public section


/-- The affine-$D$ adjacency predicate is decidable. -/
instance (n i j : ℕ) : Decidable (affinDCond n i j) := by unfold affinDCond; infer_instance
