/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.
-/

module
public import Mathlib
public import Def.LinearAlgebra.Matrix.Determinant.LGV2.Part28
@[expose] public section
open Finset BigOperators Matrix


namespace LGV

variable {V : Type*} [DecidableEq V] {K : Type*} [CommRing K]
variable {V : Type*} [DecidableEq V]
/-- A path tuple in the LGV1 style: k paths from A to B where each path is a list of steps. -/
structure LatticePath'Tuple (k : ℕ) (A B : kVertex (ℤ × ℤ) k) where
  /-- The paths in the tuple -/
  paths : Fin k → LatticePath'
  /-- Each path goes from A_i to B_i -/
  valid : ∀ i, LatticePath'.endpoint (paths i) (A i) = B i

end LGV
