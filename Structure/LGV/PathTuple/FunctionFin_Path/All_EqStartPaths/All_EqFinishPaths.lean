/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.
-/

module
public import Mathlib
public import Def.LinearAlgebra.Matrix.Determinant.LGV2.Part3
@[expose] public section
open Finset BigOperators Matrix


namespace LGV

variable {V : Type*} [DecidableEq V] {K : Type*} [CommRing K]
/-- A path tuple from 𝐀 to 𝐁 is a k-tuple (p₁, ..., pₖ) where pᵢ is a path from Aᵢ to Bᵢ.
    Definition def.lgv.path-tups(c) -/
structure PathTuple {V : Type*} [DecidableEq V] (D : SimpleDigraph V) (k : ℕ)
    (A B : kVertex V k) where
  /-- The paths in the tuple -/
  paths : Fin k → SimpleDigraph.Path D
  /-- Each path starts at the corresponding source vertex -/
  starts : ∀ i, (paths i).start = A i
  /-- Each path ends at the corresponding target vertex -/
  finishes : ∀ i, (paths i).finish = B i

end LGV
