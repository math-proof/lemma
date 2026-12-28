/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.
-/

module
public import Mathlib
public import Def.LinearAlgebra.Matrix.Determinant.LGV2.Part29
public import Def.LinearAlgebra.Matrix.Determinant.LGV1.Part9
@[expose] public section
open Finset BigOperators Matrix


namespace LGV1

/-- A path tuple from (A,A') to (B,B') or (B',B) with a sign.
    Sign is +1 for (B,B') and -1 for (B',B). -/
structure SignedPathTuple2 (A A' B B' : LatticePoint) where
  /-- The first path -/
  path0 : LatticePath
  /-- The second path -/
  path1 : LatticePath
  /-- Whether this is to (B,B') (true) or (B',B) (false) -/
  toBB' : Bool
  /-- Path 0 goes from A to its destination -/
  valid0 : path0.isPathFromTo A (if toBB' then B else B')
  /-- Path 1 goes from A' to its destination -/
  valid1 : path1.isPathFromTo A' (if toBB' then B' else B)

end LGV1
