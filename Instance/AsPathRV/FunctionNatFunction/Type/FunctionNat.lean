module
public import Class.Probability.JointRv
@[expose] public section


/-- Time-indexed process: binder `X` becomes the path-valued RV `fun ω t ↦ X t ω`. -/
@[reducible]
instance (priority := 1000) AsPathRV.process {Ω α : Type*} :
    AsPathRV (ℕ → Ω → α) Ω (ℕ → α) where
  path f := fun ω t ↦ f t ω
