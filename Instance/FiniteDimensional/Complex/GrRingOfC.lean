module
public import Theorem.v1.Atlas.TensorCategories.code.StarAlgebra
public import Theorem.Category.Atlas.v1.TensorCategories.code.StarAlgebra
public import Theorem.Category.Atlas.v1.TensorCategories.code.FrobeniusPerron
public import Def.v1.Atlas.TensorCategories.code.FrobeniusPerron.Part6
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Def.v1.Atlas.TensorCategories.code.StarAlgebraCorollaries.Part2
public import Instance.Ring.GrRingOfC
public import Instance.Algebra.Complex.GrRingOfC
public import Instance.StarRing.GrRingOfC
public import Instance.StarModule.Complex.GrRingOfC
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
open Finset Complex

@[expose] public section

namespace FusionRing

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : FusionRing ι)

noncomputable section

namespace GrRingOfC

variable {R : FusionRing ι}

instance instFiniteDimensional : FiniteDimensional ℂ (GrRingOfC R) := by
  apply FiniteDimensional.of_surjective
    (show (ι → ℂ) →ₗ[ℂ] GrRingOfC R from
      { toFun := fun f => ⟨f⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun c f => rfl })
    (fun ⟨f⟩ => ⟨f, rfl⟩)

end GrRingOfC
end
end FusionRing
