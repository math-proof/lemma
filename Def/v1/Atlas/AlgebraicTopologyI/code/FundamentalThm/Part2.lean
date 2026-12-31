module
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Instance.Epi.FPi
public import Def.v1.Atlas.AlgebraicTopologyI.code.FundamentalThm


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/FundamentalThm.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

open CategoryTheory Category Limits ChainComplex HomologicalComplex

universe v u

namespace FundamentalThm

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Resolution

variable {Z : C}

/-- The degree-zero component of the lift of `f : Y ⟶ Z` to a chain map between resolutions:
factor `P.π.f 0 ≫ f` through the epi `Q.π.f 0`, using projectivity of `P.complex.X 0`. -/
def liftFZero {Y Z : C} (f : Y ⟶ Z)
    (P : ProjectiveResolution Y) (Q : Resolution Z) :
    P.complex.X 0 ⟶ Q.complex.X 0 :=
  @Projective.factorThru C inferInstance (P.complex.X 0) Z (Q.complex.X 0)
    (by infer_instance) (P.π.f 0 ≫ f) (Q.π.f 0) (FundamentalThm.Resolution.epi_π_f Q 0)

set_option backward.isDefEq.respectTransparency false in
/-- The degree-one component of the lift of `f` to a chain map: use exactness of `Q` at degree
zero together with projectivity of `P.complex.X 1` to lift `d ≫ liftFZero f P Q` along `d`. -/
def liftFOne {Y Z : C} (f : Y ⟶ Z)
    (P : ProjectiveResolution Y) (Q : Resolution Z) :
    P.complex.X 1 ⟶ Q.complex.X 1 := by
  have hcomm : Q.complex.d 1 0 ≫ Q.π.f 0 = 0 := by
    rw [← Q.π.comm 1 0, single_obj_d, comp_zero]
  have hfac : liftFZero f P Q ≫ Q.π.f 0 = P.π.f 0 ≫ f := by
    dsimp [liftFZero]
    exact @Projective.factorThru_comp C inferInstance _ _ _
      (by infer_instance) (P.π.f 0 ≫ f) (Q.π.f 0) (FundamentalThm.Resolution.epi_π_f Q 0)
  exact (ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk (Q.complex.d 1 0) (Q.π.f 0) hcomm)
    Q.isColimitCokernelCofork).liftFromProjective
      (P.complex.d 1 0 ≫ liftFZero f P Q)
      (by rw [assoc, hfac, ← assoc, P.complex_d_comp_π_f_zero, zero_comp])

end Resolution
end FundamentalThm
end
