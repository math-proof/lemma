/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/GroupCohomology.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Def.v1.Atlas.NumberTheoryI.code.GroupCohomology.Part8
public import Abbrev.ProjectiveResolutionRMod.ChainComplexModuleCat_Nat

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace LongExactDerived

open CategoryTheory

universe v

variable {R : Type v} [Ring R]

def homotopyOp {ι : Type*} {V : Type*} [Category V] [Preadditive V]
    {c : ComplexShape ι} {C D : HomologicalComplex V c}
    {f g : C ⟶ D} (h : Homotopy f g) : Homotopy
    ((HomologicalComplex.opFunctor V c).map f.op)
    ((HomologicalComplex.opFunctor V c).map g.op) :=
  Homotopy.op h

noncomputable def homStarFunctor (A : ModuleCat.{v} R) :
    (ChainComplexDef.ChainComplexRMod R)ᵒᵖ ⥤
    HomologicalComplex AddCommGrpCat.{v} (ComplexShape.down ℕ).symm :=
  HomologicalComplex.opFunctor _ _ ⋙ (preadditiveYoneda.obj A).mapHomologicalComplex _

end LongExactDerived
end
