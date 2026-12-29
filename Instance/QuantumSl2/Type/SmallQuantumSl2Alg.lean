module
public import Theorem.v1.Atlas.TensorCategories.code.QuantumSl2Concrete.Part4
@[expose] public section


namespace SmallQuantumSl2.SmallQuantumSl2Alg

section

variable {n : ℕ} {k : Type*} [Field k]
variable (n : ℕ) (k : Type*) [Field k] (q : k)
variable {n : ℕ} {k : Type*} [Field k] {q : k}

/-- Given Hopf data and `n ≥ 2`, `q ≠ 0`, `q^2 ≠ 1`, the small quantum algebra
`SmallQuantumSl2Alg n k q` is a `QuantumSl2`. -/
noncomputable instance instQuantumSl2
    [hd : SmallQuantumSl2HopfData n k q]
    [hn : Fact (2 ≤ n)] [hq : Fact (q ≠ 0)] [hq2 : Fact (q ^ 2 ≠ 1)] :
    QuantumSl2 k (SmallQuantumSl2Alg n k q) where
  q := q
  hq_ne_zero := hq.out
  hq_sq_ne_one := hq2.out
  K := K n k q
  Kinv := Kinv n k q
  E := E n k q
  F := F n k q
  K_mul_Kinv := K_mul_Kinv n k q (Nat.one_le_of_lt (Nat.lt_of_lt_of_le one_lt_two hn.out))
  Kinv_mul_K := Kinv_mul_K n k q (Nat.one_le_of_lt (Nat.lt_of_lt_of_le one_lt_two hn.out))
  K_E_Kinv := by

    have hKE := K_mul_E_eq n k q
    have hKKinv := K_mul_Kinv n k q (Nat.one_le_of_lt (Nat.lt_of_lt_of_le one_lt_two hn.out))
    rw [hKE, smul_mul_assoc, mul_assoc, hKKinv, mul_one]
  K_F_Kinv := by

    have hKF := K_mul_F_eq n k q
    have hKKinv := K_mul_Kinv n k q (Nat.one_le_of_lt (Nat.lt_of_lt_of_le one_lt_two hn.out))
    rw [hKF, smul_mul_assoc, mul_assoc, hKKinv, mul_one]
  EF_comm := E_mul_F_comm n k q
  comul_K := by rw [comul_eq]; exact hd.comulHom_K
  comul_E := by rw [comul_eq]; exact hd.comulHom_E
  comul_F := by rw [comul_eq]; exact hd.comulHom_F
  counit_K := by rw [counit_eq]; exact hd.counitHom_K
  counit_E := by rw [counit_eq]; exact hd.counitHom_E
  counit_F := by rw [counit_eq]; exact hd.counitHom_F
  antipode_K := by rw [antipode_eq]; exact hd.antipodeLin_K
  antipode_E := by rw [antipode_eq]; exact hd.antipodeLin_E
  antipode_F := by rw [antipode_eq]; exact hd.antipodeLin_F

end

end SmallQuantumSl2.SmallQuantumSl2Alg
