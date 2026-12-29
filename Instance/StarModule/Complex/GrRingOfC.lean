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
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
open Finset Complex

@[expose] public section

namespace FusionRing

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : FusionRing ι)

noncomputable section

namespace GrRingOfC

variable {R : FusionRing ι}

instance instStarModule : StarModule ℂ (GrRingOfC R) where
  star_smul c a := by
    ext k
    show R.grStarC (fun k => c * a.coeff k) k =
         (starRingEnd ℂ c) * R.grStarC a.coeff k
    unfold grStarC
    simp [map_mul]

end GrRingOfC
end
end FusionRing
