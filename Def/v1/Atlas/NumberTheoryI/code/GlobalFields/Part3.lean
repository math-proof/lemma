module
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Artinian.Module
public import Theorem.v1.Atlas.NumberTheoryI.code.CompleteFields.Part2
public import Lemma.Nat.Atlas.v1.NumberTheoryI.code.CompleteFields
public import Theorem.Nat.Atlas.v1.NumberTheoryI.code.KroneckerWeber
public import Def.v1.Atlas.NumberTheoryI.code.KroneckerWeber.Part5
public import Instance.Algebra.Type.Completion
public import Instance.Algebra.Type.AdicCompletion


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/GlobalFields.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

open NumberField NumberField.InfinitePlace Module Fintype IsDedekindDomain

section TensorProductDecomposition

set_option maxHeartbeats 2000000

set_option synthInstance.maxHeartbeats 80000

def algebraMapLToCompletion {K L : Type*} [Field K] [Field L]
    [NumberField L] [Algebra K L] (w : NumberField.InfinitePlace L) :
    L →ₐ[K] w.Completion where
  toFun := algebraMap L w.Completion
  map_one' := map_one _
  map_mul' := map_mul _
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' := fun _ => rfl

set_option backward.isDefEq.respectTransparency false in
def completionEmbedding {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L]
    (v : NumberField.InfinitePlace K)
    (w : NumberField.InfinitePlace L) (hw : w.comap (algebraMap K L) = v) :
    v.Completion →ₐ[K] w.Completion := by
  haveI : w.LiesOver v := ⟨by
    have h1 : (w.comap (algebraMap K L)).1 = v.1 := by rw [hw]
    rw [← h1]; rfl⟩
  exact {
    toRingHom := NumberField.LiesOver.completionMap v w
    commutes' := fun r => by
      show (NumberField.LiesOver.completionMap v w) (algebraMap K v.Completion r) =
        (algebraMap L w.Completion) (algebraMap K L r)
      have h : algebraMap K v.Completion r =
          ((WithAbs.toAbs v.1 r : WithAbs v.1) : v.Completion) := rfl
      have hr : ((algebraMap L w.Completion) (algebraMap K L r)).toCompletion =
          ((WithAbs.toAbs w.1 (algebraMap K L r) : WithAbs w.1) : w.1.Completion) := rfl
      rw [h, NumberField.LiesOver.completionMap_coe]
      apply NumberField.InfinitePlace.Completion.ext
      rw [NumberField.InfinitePlace.Completion.coe_toCompletion, hr]
      simp [WithAbs.algebraMap_left_apply, WithAbs.algebraMap_right_apply]
  }

def canonicalMap {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L]
    (v : NumberField.InfinitePlace K) :
    TensorProduct K L v.Completion →ₐ[K]
      ((w : { w : NumberField.InfinitePlace L // w.comap (algebraMap K L) = v }) →
        w.val.Completion) :=
  Pi.algHom K
    (fun (w : { w : NumberField.InfinitePlace L // w.comap (algebraMap K L) = v }) =>
      w.val.Completion)
    (fun (w : { w : NumberField.InfinitePlace L // w.comap (algebraMap K L) = v }) =>
      Algebra.TensorProduct.productMap
        (algebraMapLToCompletion w.val)
        (completionEmbedding v w.val w.prop))

end TensorProductDecomposition
end
