/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/FC/OeisA108081_count_words_in_x_is_a_shifted.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib
public import Def.FC.OeisA108081_count_words_in_x_is_a_shifted.Part7
public import Inductive.OeisA108081.CoordForest.nil.consReflTransGenCoordExpandCoordForest

@[expose] public section

namespace OeisA108081

open Nat


def rightIndex (q : EdgeCoord) : ℤ := q.1 - if q.2 then 1 else 0


def CoordAdjacent (q r : EdgeCoord) : Prop :=
  r.1 = q.1 ∨ r.1 = rightIndex q ∨ r.1 = rightIndex q + 1

end OeisA108081
