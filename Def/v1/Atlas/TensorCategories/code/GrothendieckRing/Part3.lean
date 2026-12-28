/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Def.v1.Atlas.TensorCategories.code.FrobeniusPerron.Part6
public import Theorem.Category.Atlas.v1.TensorCategories.code.FrobeniusPerron
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Ring.Defs
public import Def.v1.Atlas.TensorCategories.code.GrothendieckRing.Part2
public import Structure.FusionRing.FusionRingHom.Function_Function_Int.All_Eq_IteEq_Unit_10.All_EqSumS_Fun
public import Theorem.v1.Atlas.TensorCategories.code.GrothendieckRing
public import Instance.Ring.GrRingOfLemmas
public import Instance.Ring.GrRingOf

@[expose] public section

set_option maxHeartbeats 800000

open Finset


namespace FusionRing

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : FusionRing ι)

/-- The integer-valued action of a FusionRingHom on GrRing elements: linear extension
of the matrix φ.M along the basis. -/
def FusionRingHom.grMap
    {ι : Type*} [DecidableEq ι] [Fintype ι]
    {κ : Type*} [DecidableEq κ] [Fintype κ]
    {R : FusionRing ι} {S : FusionRing κ}
    (φ : FusionRingHom R S) (f : GrRing ι) : GrRing κ :=
  fun l => Finset.univ.sum fun i => f i * φ.M i l

/-- The ring homomorphism GrRingOf R →+* GrRingOf S induced by a FusionRingHom. -/
def FusionRingHom.inducedRingHom
    {ι : Type*} [DecidableEq ι] [Fintype ι]
    {κ : Type*} [DecidableEq κ] [Fintype κ]
    {R : FusionRing ι} {S : FusionRing κ}
    (φ : FusionRingHom R S) :
    GrRingOf R →+* GrRingOf S where
  toFun a := ⟨φ.grMap a.coeff⟩
  map_one' := by
    ext l; show φ.grMap R.grOne l = S.grOne l
    simp [FusionRingHom.grMap, grOne, φ.map_unit]
  map_mul' a b := by
    ext l
    show φ.grMap (R.grMul a.coeff b.coeff) l = S.grMul (φ.grMap a.coeff) (φ.grMap b.coeff) l
    simp only [FusionRingHom.grMap, grMul]
    calc
      (∑ x : ι, (∑ i : ι, ∑ j : ι, a.coeff i * b.coeff j * (R.N i j x : ℤ)) * φ.M x l)
          = ∑ i : ι, ∑ j : ι, ∑ x : ι,
              a.coeff i * b.coeff j * ((R.N i j x : ℤ) * φ.M x l) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
            congr 1; ext i; congr 1; ext j; congr 1; ext x; ring
      _ = ∑ i : ι, ∑ j : ι, ∑ p : κ, ∑ q : κ,
              a.coeff i * b.coeff j * (φ.M i p * φ.M j q * (S.N p q l : ℤ)) := by
            congr 1; ext i; congr 1; ext j
            rw [← Finset.mul_sum, φ.map_mul]
            simp_rw [Finset.mul_sum]
      _ = ∑ p : κ, ∑ q : κ, ∑ i : ι, ∑ j : ι,
              a.coeff i * b.coeff j * (φ.M i p * φ.M j q * (S.N p q l : ℤ)) := by
            conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext p; arg 2; ext i; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
      _ = ∑ p : κ, ∑ q : κ,
              (∑ i : ι, a.coeff i * φ.M i p) * (∑ j : ι, b.coeff j * φ.M j q) *
                (S.N p q l : ℤ) := by
            congr 1; ext p; congr 1; ext q
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            conv_rhs => rw [Finset.sum_comm]
            congr 1; ext i; congr 1; ext j; ring
  map_zero' := by
    ext l; show (Finset.univ.sum fun i => (0 : GrRingOf R).coeff i * φ.M i l) = 0
    simp
  map_add' a b := by
    ext l
    show φ.grMap (fun k => a.coeff k + b.coeff k) l =
         φ.grMap a.coeff l + φ.grMap b.coeff l
    simp [FusionRingHom.grMap, add_mul, Finset.sum_add_distrib]

end FusionRing

/-- The fusion ring of representations of ℤ/2, with basis Fin 2 and product
given by addition modulo 2. -/
def repZ2 : FusionRing (Fin 2) where
  unit := 0
  N i j k := if (i.val + j.val) % 2 = k.val then 1 else 0
  star := id
  star_star := by decide
  unit_mul := by decide
  mul_unit := by decide
  duality := by decide
  assoc := by decide
  N_star_transpose := by decide
