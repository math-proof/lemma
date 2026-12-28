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
public import Def.v1.Atlas.NumberTheoryI.code.GroupCohomology.Part5
public import Structure.GroupCohomology.IsLeftExact.MonoF.Exact
@[expose] public section
open CategoryTheory


namespace GroupCohomology

universe u
open CategoryTheory.Limits CategoryTheory.ShortComplex
variable {k : Type u} [CommRing k] {G : Type u} [Group G]
section
variable {C' : Type*} [Category C'] [Limits.HasZeroMorphisms C']
structure IsRightExact (S : ShortComplex C') : Prop where
  exact : S.Exact
  epi_g : Epi S.g
end

end GroupCohomology
