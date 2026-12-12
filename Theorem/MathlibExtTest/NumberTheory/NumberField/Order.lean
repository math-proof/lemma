/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/NumberTheory/NumberField/Order.lean -/
module

public import Def.NumberTheory.NumberField.Order
public import Lemma.Nat.NumberField.Order
open Nat

public section

-- Clause elimination
example {K : Type*} [Field K] [NumberField K] {O : Subalgebra ℤ K}
  (hO : NumberField.IsOrder K O) : O ≤ integralClosure ℤ K :=
  Nat.NumberField.Order hO

example {K : Type*} [Field K] [NumberField K] {O : Subalgebra ℤ K}
  (hO : NumberField.IsOrder K O) : IsFractionRing O K :=
  Nat.NumberField.Order.isFractionRing hO

-- Membership in an order implies integrality over ℤ
example {K : Type*} [Field K] [NumberField K] {O : Subalgebra ℤ K}
  (hO : NumberField.IsOrder K O) {x : K} (hx : x ∈ O) : IsIntegral ℤ x := by
  have hx' : x ∈ integralClosure ℤ K := Nat.NumberField.Order hO hx
  exact hx'

-- Maximal-order boundary
example (K : Type*) [Field K] [NumberField K] :
  NumberField.IsOrder K (integralClosure ℤ K) :=
  Nat.NumberField.Order.isOrder_integralClosure (K := K)

-- Concrete quotient witness for arbitrary x : K
example {K : Type*} [Field K] [NumberField K] {O : Subalgebra ℤ K}
  (hO : NumberField.IsOrder K O) (x : K) :
  ∃ (a b : O), b ≠ 0 ∧ (a : K) / (b : K) = x :=
  Nat.NumberField.Order.exists_div_eq (x := x) hO

-- Same witness via div_surjective with local instance
example {K : Type*} [Field K] [NumberField K] {O : Subalgebra ℤ K}
  (hO : NumberField.IsOrder K O) (x : K) :
  ∃ (a b : O), b ≠ 0 ∧ (a : K) / (b : K) = x := by
  let _ : IsFractionRing O K := Nat.NumberField.Order.isFractionRing hO
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := O) x
  exact ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, by simpa using hab⟩
