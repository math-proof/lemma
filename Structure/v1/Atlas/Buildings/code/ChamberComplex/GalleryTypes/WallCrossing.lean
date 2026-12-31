/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/GalleryTypes/WallCrossing.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Def.v1.Atlas.Buildings.code.ChamberComplex.Folding.Part3
public import Lemma.List.All.All_Imp_Imp.IsChain.Ne
public import Lemma.List.Any.of.Not.In_A.IsChainA
public import Def.v1.Atlas.Buildings.code.Building.Convexity
public import Def.v1.Atlas.Buildings.code.ChamberComplex.GalleryTypes.WallCrossing
public section

open scoped Classical

variable {V : Type*} [DecidableEq V]


namespace ChamberComplex

/-- Two chambers lie on opposite sides of the wall of a folding `f`: one is fixed and the other
is moved. -/
def OppositeSides {K : ChamberComplex V} (f : Folding K) (C D : Finset V) : Prop :=
  (C.image f.morph.toFun = C ∧ D.image f.morph.toFun ≠ D) ∨
  (D.image f.morph.toFun = D ∧ C.image f.morph.toFun ≠ C)

/-- *Wall-crossing properties*: in a minimal gallery, two same-side endpoints give no wall
crossings, opposite-side endpoints give at least one wall crossing, and minimal galleries cross
each wall at most once. -/
structure WallCrossingProperties (K : ChamberComplex V) where
  both_fixed_no_crossing :
    ∀ (f : Folding K) (C D : Finset V),
      K.toSimplicialComplex.IsMaximal C →
      K.toSimplicialComplex.IsMaximal D →
      C.image f.morph.toFun = C →
      D.image f.morph.toFun = D →
      ∀ (g : Gallery K.toSimplicialComplex),
        g.Connects C D →
        g.length = galleryDist K.toSimplicialComplex C D →
        g.WallCrossings f = ∅
  both_moved_no_crossing :
    ∀ (f : Folding K) (C D : Finset V),
      K.toSimplicialComplex.IsMaximal C →
      K.toSimplicialComplex.IsMaximal D →
      C.image f.morph.toFun ≠ C →
      D.image f.morph.toFun ≠ D →
      ∀ (g : Gallery K.toSimplicialComplex),
        g.Connects C D →
        g.length = galleryDist K.toSimplicialComplex C D →
        g.WallCrossings f = ∅
  opposite_at_least_one :
    ∀ (f : Folding K) (C D : Finset V),
      K.toSimplicialComplex.IsMaximal C →
      K.toSimplicialComplex.IsMaximal D →
      OppositeSides f C D →
      ∀ (g : Gallery K.toSimplicialComplex),
        g.Connects C D →
        ∃ i, i ∈ g.WallCrossings f
  at_most_one_crossing :
    ∀ (f : Folding K) (C D : Finset V),
      K.toSimplicialComplex.IsMaximal C →
      K.toSimplicialComplex.IsMaximal D →
      ∀ (g : Gallery K.toSimplicialComplex),
        g.Connects C D →
        g.length = galleryDist K.toSimplicialComplex C D →
        ∀ i j : Fin (g.chambers.length - 1),
          i ∈ g.WallCrossings f →
          j ∈ g.WallCrossings f →
          i = j

end ChamberComplex
