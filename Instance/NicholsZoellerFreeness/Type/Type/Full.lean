module
public import Theorem.v1.Atlas.TensorCategories.code.NicholsZoeller
public import Theorem.Category.Atlas.v1.TensorCategories.code.NicholsZoeller
public import Theorem.Category.Atlas.v1.TensorCategories.code.QuasiTensorFunctorProjective
public import Class.CategoryTheory.SurjectiveQuasiTensorFunctor.Type.Field.Type.Category.MonoidalCategory.Abelian.Type.Category.MonoidalCategory.Abelian
public import Def.SubHopfAlgebra.LinearEquiv.Type.Type
@[expose] public section


section

variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]
variable [FiniteDimensional k H]

/-- Nichols-Zoeller freeness instance for the trivial inclusion `H ⊆ H`: `H` is free
of rank one over itself, with `finrank` dividing trivially. -/
instance nicholsZoellerFull :
    NicholsZoellerFreeness k H (SubHopfAlgebra.full k H) where
  free := Module.Free.of_equiv (SubHopfAlgebra.fullSemilinearEquiv k H)
  finite := by
    constructor
    refine ⟨{1}, ?_⟩
    rw [eq_top_iff]
    intro h _
    have : h = (⟨h, Algebra.mem_top⟩ : ↥(SubHopfAlgebra.full k H)) • (1 : H) := by
      simp [Subalgebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton.mpr rfl)))
  finrank_dvd := by
    have h : Module.finrank k (SubHopfAlgebra.full k H) = Module.finrank k H := by
      exact LinearEquiv.finrank_eq (Subalgebra.topEquiv (R := k) (A := H)).toLinearEquiv
    rw [h]

end
