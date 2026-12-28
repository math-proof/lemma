module
public import Instance.AddGroup.SI_dimensions
@[expose] public section


instance SI_dimensions.instAddCommGroup : AddCommGroup SI_dimensions where
  add_comm d₁ d₂ := by
    simp_rw [HAdd.hAdd, Add.add]; simp [add_comm]
