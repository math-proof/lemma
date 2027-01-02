module
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Structure.v1.Atlas.TensorCategories.code.QuasiTensorFunctor.Part3
public import Lemma.Category.Atlas.v1.TensorCategories.code.QuasiTensorFunctor
public import Theorem.Category.Atlas.v1.TensorCategories.code.MonoidalFunctorsCohomology
public import Abbrev.v1.Atlas.TensorCategories.code.QuasiBialgebra
public import Def.v1.Atlas.TensorCategories.code.MonoidalFunctorsCohomology.Part5
public import Abbrev.v1.Atlas.TensorCategories.code.Twists
open scoped TensorProduct
open CategoryTheory TensorCategories


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Twists.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
universe u


section QuasiHopfTwist

open scoped TensorProduct

universe v

variable {R : Type u} [CommSemiring R]

variable {H : Type v} [Semiring H] [Algebra R H]

variable [qh : QuasiHopfAlgebra R H]

/-- Twisted `α`-element of a quasi-Hopf algebra under a twist `tw`. -/
noncomputable def QuasiBialgebraTwist.twistedAlpha
    (tw : QuasiBialgebraTwist R H) : H :=
  QuasiBialgebra.sAlphaMap R H qh.S.toLinearMap qh.α_elem (tw.J : H ⊗[R] H)

/-- Twisted `β`-element of a quasi-Hopf algebra under a twist `tw`. -/
noncomputable def QuasiBialgebraTwist.twistedBeta
    (tw : QuasiBialgebraTwist R H) : H :=
  QuasiBialgebra.betaSMap R H qh.S.toLinearMap qh.β_elem (↑tw.J⁻¹ : H ⊗[R] H)

end QuasiHopfTwist


section Thm_1_35_6

open TensorCategories CategoryTheory

/-- Opaque placeholder for the representation category `Rep(H)` of a quasi-Hopf
algebra `H`. -/
opaque QuasiRepCat (k : Type u) [Field k]
    (H : Type u) [Ring H] [Algebra k H] [QuasiHopfAlgebra k H] : Type u := PUnit

/-- The placeholder `QuasiRepCat k H` carries the terminal category structure, so that
statements about equivalences of representation categories are well-typed. -/
instance quasiRepCatCategory (k : Type u) [Field k]
    (H : Type u) [Ring H] [Algebra k H] [QuasiHopfAlgebra k H] :
    CategoryTheory.Category.{0, u} (QuasiRepCat k H) where
  toCategoryStruct :=
    { Hom := fun (_ _ : QuasiRepCat k H) => PUnit
      id := fun (_ : QuasiRepCat k H) => PUnit.unit
      comp := fun (_ _ : PUnit) => PUnit.unit }
  id_comp := fun (_ : PUnit) => Subsingleton.elim _ _
  comp_id := fun (_ : PUnit) => Subsingleton.elim _ _
  assoc := fun (_ _ _ : PUnit) => Subsingleton.elim _ _

end Thm_1_35_6

section CocycleH2

universe uu vv

variable (G : Type uu) [Group G] (A : Type vv) [CommGroup A]

/-- The set of group 2-cocycles `G × G → A`. -/
def Cocycle2 := { μ : Cochain2 G A // IsCocycle2 G A μ }

/-- Setoid on 2-cocycles induced by cohomologousness (differing by a coboundary). -/
def cocycleCohomologousSetoid : Setoid (Cocycle2 G A) :=
  Setoid.comap Subtype.val (cohomologous2Setoid G A)

/-- The second group cohomology `H²(G, A)`: cohomology classes of 2-cocycles. -/
def CocycleH2 := Quotient (cocycleCohomologousSetoid G A)

end CocycleH2
