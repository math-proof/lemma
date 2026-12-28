module
import all Instance.v1.Atlas.AlgebraicTopologyI.code.Section29.Part2
import all Instance.GOne.SingularCohomologyFamily
import all Def.v1.Atlas.AlgebraicTopologyI.code.Section29.Part2
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section10.Part24
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section10
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section26
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section27
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section26.Part8
public import Abbrev.v1.Atlas.AlgebraicTopologyI.code.Section27
public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Instance.GOne.SingularCohomologyFamily
open DirectSum GradedMonoid
open CategoryTheory AlgebraicTopology Limits AlgebraicTopologyI


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section29.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

namespace SingularCohomology

variable (R : Type) [CommRing R]

/-- The natural-number cast $\mathbb{N} \to H^0(X; R)$, defined recursively as
$n \mapsto n \cdot 1_{H^*(X; R)}$. Provides the `natCast` field for the graded
ring structure on $H^*(X; R)$. -/
def cupProduct_natCast
    (R : Type) [CommRing R] (X : TopCat.{0}) :
    ℕ → singularCohomologyFamily R X 0
  | 0 => 0
  | n + 1 => cupProduct_natCast R X n + GradedMonoid.GOne.one


/-- The integer cast $\mathbb{Z} \to H^0(X; R)$, extending the natural-number cast
by negation on negative integers. Provides the `intCast` field for the graded
ring structure. -/
def cupProduct_intCast
    (R : Type) [CommRing R] (X : TopCat.{0}) :
    ℤ → singularCohomologyFamily R X 0
  | Int.ofNat n => cupProduct_natCast R X n
  | Int.negSucc n => -cupProduct_natCast R X (n + 1)

/-- Graded ring structure on the cohomology family $n \mapsto H^n(X; R)$,
assembling unit, associativity, distributivity and the natural/integer casts
proved above. This is what promotes $H^*(X; R) = \bigoplus_n H^n(X; R)$ to a ring
under cup product. -/
def cohomologyAlgebraMap
    (R : Type) [CommRing R] (X : TopCat.{0}) :
    R →+ singularCohomologyFamily R X 0 where
  toFun r := r • cohomologyUnit R X
  map_zero' := by simp [zero_smul]
  map_add' r s := by simp [add_smul]

/-- Graded ring of the cup product. The three admitted laws follow the Atlas source. -/
@[reducible]
def instGRingCohomologyFamily
    (R : Type) [CommRing R] (X : TopCat.{0}) :
    DirectSum.GRing (singularCohomologyFamily R X) := by
  have cupProduct_unit_left (q : ℕ)
      (y : singularCohomologyFamily R X q) :
      cast (congrArg (singularCohomologyFamily R X) (Nat.zero_add q))
        ((cupProduct R X 0 q).hom (cohomologyUnit R X ⊗ₜ[R] y)) = y := by sorry
  have cupProduct_one_mul
      (a : GradedMonoid (singularCohomologyFamily R X)) :
      (1 : GradedMonoid (singularCohomologyFamily R X)) * a = a := by
    obtain ⟨q, y⟩ := a
    exact Sigma.ext (Nat.zero_add q)
      (heq_of_cast_eq _ (cupProduct_unit_left q y))
  have cupProduct_graded_comm
      (p q : ℕ) (x : singularCohomologyFamily R X p) (y : singularCohomologyFamily R X q) :
      GradedMonoid.GMul.mul x y =
        (((p : ℤ) * (q : ℤ)).negOnePow : ℤ) •
          cast (congrArg (singularCohomologyFamily R X) (Nat.add_comm q p))
            (GradedMonoid.GMul.mul y x) := by sorry
  have cupProduct_mul_one
      (a : GradedMonoid (singularCohomologyFamily R X)) :
      a * (1 : GradedMonoid (singularCohomologyFamily R X)) = a := by
    obtain ⟨p, x⟩ := a
    have h_comm := cupProduct_graded_comm p 0 x GOne.one
    have sign_simp : (((p : ℤ) * (↑(0 : ℕ) : ℤ)).negOnePow : ℤ) = 1 := by
      simp [mul_zero, Int.negOnePow_zero]
    have h1 : (GradedMonoid.mk p x : GradedMonoid (singularCohomologyFamily R X)) * 1 =
        1 * (GradedMonoid.mk p x) := by
      show GradedMonoid.mk (p + 0) (GMul.mul x GOne.one) =
        GradedMonoid.mk (0 + p) (GMul.mul GOne.one x)
      congr 1
      · omega
      · rw [h_comm, sign_simp, one_smul]
        exact cast_heq _ _
    exact h1.trans (cupProduct_one_mul ⟨p, x⟩)
  have cupProduct_hom_assoc
      (p q r : ℕ) (x : singularCohomologyFamily R X p)
      (y : singularCohomologyFamily R X q) (z : singularCohomologyFamily R X r) :
      cast (congrArg (singularCohomologyFamily R X) (Nat.add_assoc p q r))
        ((cupProduct R X (p + q) r).hom ((cupProduct R X p q).hom (x ⊗ₜ[R] y) ⊗ₜ[R] z)) =
      (cupProduct R X p (q + r)).hom (x ⊗ₜ[R] (cupProduct R X q r).hom (y ⊗ₜ[R] z)) := by sorry
  have cupProduct_mul_assoc
      (a b c : GradedMonoid (singularCohomologyFamily R X)) :
      a * b * c = a * (b * c) := by
    obtain ⟨p, x⟩ := a
    obtain ⟨q, y⟩ := b
    obtain ⟨r, z⟩ := c
    exact Sigma.ext (Nat.add_assoc p q r) (heq_of_cast_eq _ (cupProduct_hom_assoc p q r x y z))
  have cupProduct_mul_zero
      {i j : ℕ} (a : singularCohomologyFamily R X i) :
      GradedMonoid.GMul.mul a (0 : singularCohomologyFamily R X j) = 0 := by
    show cupMul R X a 0 = 0
    simp only [cupMul, TensorProduct.tmul_zero, map_zero]
  have cupProduct_zero_mul
      {i j : ℕ} (b : singularCohomologyFamily R X j) :
      GradedMonoid.GMul.mul (0 : singularCohomologyFamily R X i) b = 0 := by
    show cupMul R X 0 b = 0
    simp only [cupMul, TensorProduct.zero_tmul, map_zero]
  have cupProduct_mul_add
      {i j : ℕ} (a : singularCohomologyFamily R X i) (b c : singularCohomologyFamily R X j) :
      GradedMonoid.GMul.mul a (b + c) =
        GradedMonoid.GMul.mul a b + GradedMonoid.GMul.mul a c := by
    show cupMul R X a (b + c) = cupMul R X a b + cupMul R X a c
    simp only [cupMul, TensorProduct.tmul_add, map_add]
  have cupProduct_add_mul
      {i j : ℕ} (a b : singularCohomologyFamily R X i) (c : singularCohomologyFamily R X j) :
      GradedMonoid.GMul.mul (a + b) c =
        GradedMonoid.GMul.mul a c + GradedMonoid.GMul.mul b c := by
    show cupMul R X (a + b) c = cupMul R X a c + cupMul R X b c
    simp only [cupMul, TensorProduct.add_tmul, map_add]
  have cupProduct_natCast_zero :
      cupProduct_natCast R X 0 = 0 := rfl
  have cupProduct_natCast_succ (n : ℕ) :
      cupProduct_natCast R X (n + 1) = cupProduct_natCast R X n + GradedMonoid.GOne.one := rfl
  have cupProduct_intCast_ofNat (n : ℕ) :
      cupProduct_intCast R X ↑n = cupProduct_natCast R X n := rfl
  have cupProduct_intCast_negSucc (n : ℕ) :
      cupProduct_intCast R X (Int.negSucc n) = -cupProduct_natCast R X (n + 1) := rfl
  exact {
    mul_zero := cupProduct_mul_zero
    zero_mul := cupProduct_zero_mul
    mul_add := cupProduct_mul_add
    add_mul := cupProduct_add_mul
    one_mul := cupProduct_one_mul
    mul_one := cupProduct_mul_one
    mul_assoc := cupProduct_mul_assoc
    natCast := cupProduct_natCast R X
    natCast_zero := cupProduct_natCast_zero
    natCast_succ := cupProduct_natCast_succ
    intCast := cupProduct_intCast R X
    intCast_ofNat := cupProduct_intCast_ofNat
    intCast_negSucc_ofNat := cupProduct_intCast_negSucc
  }

attribute [instance] instGRingCohomologyFamily

/-- Scalars act by cup product with the corresponding multiple of the unit. -/
@[reducible]
def instGAlgebraCohomologyFamily
    (R : Type) [CommRing R] (X : TopCat.{0}) :
    DirectSum.GAlgebra R (singularCohomologyFamily R X) := by
  have left (r : R) (x : GradedMonoid (singularCohomologyFamily R X)) :
      GradedMonoid.mk _ (cohomologyAlgebraMap R X r) * x = r • x := by
    refine Eq.trans ?_ (congrArg (fun a => r • a) (one_mul x))
    obtain ⟨q, y⟩ := x
    change @GradedMonoid.mk ℕ (singularCohomologyFamily R X) (0 + q) ((cupProduct R X 0 q).hom ((r • cohomologyUnit R X) ⊗ₜ[R] y)) =
      @GradedMonoid.mk ℕ (singularCohomologyFamily R X) (0 + q) (r • (cupProduct R X 0 q).hom (cohomologyUnit R X ⊗ₜ[R] y))
    rw [← TensorProduct.smul_tmul', map_smul]
  have right (r : R) (x : GradedMonoid (singularCohomologyFamily R X)) :
      x * GradedMonoid.mk _ (cohomologyAlgebraMap R X r) = r • x := by
    refine Eq.trans ?_ (congrArg (fun a => r • a) (mul_one x))
    obtain ⟨q, y⟩ := x
    change @GradedMonoid.mk ℕ (singularCohomologyFamily R X) (q + 0) ((cupProduct R X q 0).hom (y ⊗ₜ[R] (r • cohomologyUnit R X))) =
      @GradedMonoid.mk ℕ (singularCohomologyFamily R X) (q + 0) (r • (cupProduct R X q 0).hom (y ⊗ₜ[R] cohomologyUnit R X))
    rw [TensorProduct.tmul_smul, map_smul]
  exact {
    toFun := cohomologyAlgebraMap R X
    map_one := by change (1 : R) • cohomologyUnit R X = cohomologyUnit R X; simp
    map_mul := by
      intro r t
      refine Eq.trans ?_ (left r ⟨0, cohomologyAlgebraMap R X t⟩).symm
      change GradedMonoid.mk 0 ((r * t) • cohomologyUnit R X) =
        GradedMonoid.mk 0 (r • t • cohomologyUnit R X)
      rw [mul_smul]
    commutes := fun r x => (left r x).trans (right r x).symm
    smul_def := fun r x => (left r x).symm
  }

attribute [instance] instGAlgebraCohomologyFamily

/-- Compatibility of $R$-scalar multiplication with the algebra map:
$r \cdot x = \eta(r) \smile x$. Together with the previous lemmas this gives the
$R$-algebra structure on $H^*(X; R)$. -/
def CupProductAlgebra.equiv (X : TopCat.{0}) :
    CupProductAlgebra R X ≃
      DirectSum ℕ (singularCohomologyFamily R X) where
  toFun a := a.toDirectSum
  invFun d := ⟨d⟩
  left_inv _ := rfl
  right_inv _ := rfl


/-- The ring structure on $H^*(X; R) = \bigoplus_n H^n(X; R)$, transferred from
the direct sum along `CupProductAlgebra.equiv`. -/
@[reducible]
noncomputable def instRingCupProductAlgebra
    (R : Type) [CommRing R] (X : TopCat.{0}) :
    Ring (CupProductAlgebra R X) :=
  (CupProductAlgebra.equiv R X).ring

attribute [instance] instRingCupProductAlgebra


/-- The $R$-algebra structure on the cohomology ring $H^*(X; R)$, also transferred
from the direct sum along `CupProductAlgebra.equiv`. -/
@[reducible]
noncomputable def instAlgebraCupProductAlgebra
    (R : Type) [CommRing R] (X : TopCat.{0}) :
    @Algebra R (CupProductAlgebra R X) _
      (instRingCupProductAlgebra R X).toSemiring :=
  (CupProductAlgebra.equiv R X).algebra R

attribute [instance] instAlgebraCupProductAlgebra

end SingularCohomology
end
