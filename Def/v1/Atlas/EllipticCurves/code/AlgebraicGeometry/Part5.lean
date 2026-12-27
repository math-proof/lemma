/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/AlgebraicGeometry.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Topology.Irreducible
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Instance.v1.Atlas.EllipticCurves.code.AlgebraicGeometry
public import Abbrev.Type.MvPolynomialFin3.Type
public import Abbrev.TypeMax.SetFunction.Type.Type
public import Instance.IsDomain.CoordinateRing
public import Instance.Field.AffineFunctionField

@[expose] public section

open MvPolynomial Set


noncomputable section

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

variable {σ : Type*}

/-- The canonical embedding of the coordinate ring `K[V]` into its fraction
field, the affine function field of `V`. -/
def affineFunctionField.ofCoordinateRing (V : Set (σ → K)) :
    coordinateRing K σ V →+* affineFunctionField K σ V :=
  algebraMap _ _

/-- The dimension of an affine variety `V` over `k`: the transcendence degree
over `k` of its affine function field. This realizes Definition 4.35
specialized to affine varieties. -/
noncomputable def varietyDimension (k : Type*) [Field k] (K : Type*) [Field K] [Algebra k K]
    (σ : Type*) (V : Set (σ → K)) [(vanishingIdealOfSet K V).IsPrime] : Cardinal :=
  Algebra.trdeg k (affineFunctionField K σ V)

end
