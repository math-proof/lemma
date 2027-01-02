module
public import Structure.v1.Atlas.TensorCategories.code.GrothendieckRingCategorical
@[expose] public section


/-- A based ring is unital (Definition 1.42.2(2)) if 1 itself belongs to the basis,
i.e. I₀ is a singleton. -/
def FusionCategoryBridge.BasedRing.IsUnital {ι : Type*} [DecidableEq ι] [Fintype ι]
    (B : BasedRing ι) : Prop :=
  ∃ u : ι, B.I₀ = {u}
