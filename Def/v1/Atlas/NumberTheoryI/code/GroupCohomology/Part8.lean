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
public import Def.v1.Atlas.NumberTheoryI.code.GroupCohomology.Part7
public import Abbrev.ChainHomotopy.CochainObject.Nat.CochainComplexRMod
public import Abbrev.ChainHomotopy.ModuleCat.Nat.CochainComplexRMod

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace ChainHomotopy

open CategoryTheory

universe v

variable {R : Type v} [Ring R]

def cochainCohomologyFunctor (R : Type v) [Ring R] (n : ℕ) :
    CochainComplexRMod R ⥤ ModuleCat R :=
  HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℕ) n

end ChainHomotopy

namespace LongExactDerived

open CategoryTheory

variable {R : Type v} [Ring R]

def cochainConnectingHomomorphism
    {S : ShortComplex (ChainHomotopy.CochainComplexRMod R)}
    (hS : S.ShortExact) (n : ℕ) :
    ChainHomotopy.cochainCohomology S.X₃ n ⟶ ChainHomotopy.cochainCohomology S.X₁ (n + 1) :=
  hS.δ n (n + 1) rfl

end LongExactDerived
end
