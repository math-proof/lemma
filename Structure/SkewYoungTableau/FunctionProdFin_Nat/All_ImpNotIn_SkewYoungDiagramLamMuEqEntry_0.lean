/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.
-/

module
public import Mathlib
public import Def.Combinatorics.Young.LittlewoodRichardson.Part17
public import Def.Combinatorics.Enumerative.Partition.NPartition.Part9
public import Def.GroupTheory.Perm.Basics.Part4
public import Instance.Decidable.IsInvolution
public import Theorem.MvPolynomial.LittlewoodRichardson
public import Theorem.Combinatorics.Young.SchurBasics.Part4
@[expose] public section
open Finset Matrix Polynomial MvPolynomial BigOperators
open scoped Classical


variable (N : ℕ) [NeZero N]
variable {R : Type*} [CommRing R]
/-- A skew Young tableau of shape λ/μ is a filling of Y(λ/μ) with elements of [N].
    Definition \ref{def.sf.skew-tab} in the source.

    Formally, a Young tableau of shape λ/μ is a map T : Y(λ/μ) → [N].
    We represent this as a total function `entry : Fin N × ℕ → Fin N` with a support
    condition that entries outside the skew diagram are 0.

    Young tableaux of shape λ/μ are often called "skew Young tableaux".

    Note: If μ ⊈ λ (i.e., not μ ≤ λ), then there are no Young tableaux of shape λ/μ
    because the skew diagram would be empty or malformed. -/
structure SkewYoungTableau {N : ℕ} [NeZero N] (lam mu : NPartition N) where
  /-- The filling function T : Y(λ/μ) → [N] -/
  entry : Fin N × ℕ → Fin N
  /-- The entry is only meaningful for cells in the skew diagram -/
  support : ∀ c, c ∉ skewYoungDiagram lam mu → entry c = 0
