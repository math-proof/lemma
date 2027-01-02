module
public import Instance.v1.Atlas.TensorCategories.code.ConcreteInstances
@[expose] public section


/-- A semilinear equivalence between H and the full Hopf subalgebra ↥(full H) with
respect to the inclusion ring homomorphism — used to transfer module-theoretic structure. -/
def SubHopfAlgebra.fullSemilinearEquiv (k : Type*) (H : Type*) [Field k] [Ring H]
    [HopfAlgebra k H] [FiniteDimensional k H] :
    LinearEquiv (σ := SubHopfAlgebra.full_inclRingHom k H)
      (σ' := SubHopfAlgebra.full_valRingHom k H) H H
    where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    show r * x = (⟨r, Algebra.mem_top⟩ : ↥(SubHopfAlgebra.full k H)) • x
    simp [Subalgebra.smul_def]
