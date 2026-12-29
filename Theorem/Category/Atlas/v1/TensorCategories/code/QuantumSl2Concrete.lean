module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Def.v1.Atlas.TensorCategories.code.QuantumSl2.Part2
public import Theorem.Category.Atlas.v1.TensorCategories.code.QuantumSl2
public import Theorem.v1.Atlas.TensorCategories.code.QuantumSl2Concrete.Part4
public import Instance.QuantumSl2.Type.SmallQuantumSl2Alg
import Notation.Algebra.Power
open Coalgebra HopfAlgebra SmallQuantumSl2 SmallQuantumSl2Alg
open scoped TensorProduct
public section


namespace SmallQuantumSl2

/--
[coeff_finset_sum](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumSl2Concrete.lean)
-/
theorem coeff_finset_sum
  [Field k]
  {n : ℕ}
  {s : Finset (Fin n × Fin n × Fin n)}
  {f : Fin n × Fin n × Fin n → SmallQuantumSl2 n k}
  {j : Fin n × Fin n × Fin n} :
-- imply
  (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
-- proof
  induction s using Finset.cons_induction with
  | empty => simp [Finset.sum_empty]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, coeff_add, ih]

end SmallQuantumSl2

/--
[coeff_zero'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumSl2Concrete.lean)
-/
@[path]
private theorem coeff_zero'_eq
  [Field k]
  {n : ℕ}
  {i : Fin n × Fin n × Fin n} :
-- imply
  (0 : SmallQuantumSl2 n k).coeff i = 0 := by
-- proof
  apply SmallQuantumSl2.coeff_zero' i

/--
[coeff_add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumSl2Concrete.lean)
-/
@[path]
private theorem coeff_add_eq
  [Field k]
  {n : ℕ}
  {a b : SmallQuantumSl2 n k}
  {i : Fin n × Fin n × Fin n} :
-- imply
  (a + b).coeff i = a.coeff i + b.coeff i := by
-- proof
  apply SmallQuantumSl2.coeff_add a b i

/--
[coeff_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumSl2Concrete.lean)
-/
@[path]
private theorem coeff_neg_eq
  [Field k]
  {n : ℕ}
  {a : SmallQuantumSl2 n k}
  {i : Fin n × Fin n × Fin n} :
-- imply
  (-a).coeff i = -a.coeff i := by
-- proof
  apply a.coeff_neg i

/--
[coeff_sub](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumSl2Concrete.lean)
-/
@[path]
private theorem coeff_sub_eq
  [Field k]
  {n : ℕ}
  {a b : SmallQuantumSl2 n k}
  {i : Fin n × Fin n × Fin n} :
-- imply
  (a - b).coeff i = a.coeff i - b.coeff i := by
-- proof
  apply SmallQuantumSl2.coeff_sub a b i

/--
[coeff_smul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumSl2Concrete.lean)
-/
@[path]
private theorem coeff_smul_eq
  [Field k]
  {n : ℕ}
  {r : k}
  {a : SmallQuantumSl2 n k}
  {i : Fin n × Fin n × Fin n} :
-- imply
  (r • a).coeff i = r * a.coeff i := by
-- proof
  apply a.coeff_smul r i

/--
[coeff_basisVec](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumSl2Concrete.lean)
-/
@[path]
private theorem coeff_basisVec_eq
  [Field k]
  {n : ℕ}
  {i j : Fin n × Fin n × Fin n} :
-- imply
  (basisVec i : SmallQuantumSl2 n k).coeff j = if i = j then 1 else 0 := by
-- proof
  apply SmallQuantumSl2.coeff_basisVec i j

/--
[K_pow_n_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumSl2Concrete.lean)
-/
@[path]
private theorem K_pow_n_eq_eq
  [Field k]
  {n : ℕ}
  {q : k} :
-- imply
  K n k q ^ n = 1 := by
-- proof
  apply SmallQuantumSl2Alg.K_pow_n_eq n k q

/--
[E_pow_n_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumSl2Concrete.lean)
-/
@[path]
private theorem E_pow_n_eq_eq
  [Field k]
  {n : ℕ}
  {q : k} :
-- imply
  E n k q ^ n = 0 := by
-- proof
  apply SmallQuantumSl2Alg.E_pow_n_eq n k q

/--
[F_pow_n_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumSl2Concrete.lean)
-/
@[path]
private theorem F_pow_n_eq_eq
  [Field k]
  {n : ℕ}
  {q : k} :
-- imply
  F n k q ^ n = 0 := by
-- proof
  apply SmallQuantumSl2Alg.F_pow_n_eq n k q

/--
[K_mul_E_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumSl2Concrete.lean)
-/
@[path]
private theorem K_mul_E_eq_eq
  [Field k]
  {n : ℕ}
  {q : k} :
-- imply
  K n k q * E n k q = q² • (E n k q * K n k q) := by
-- proof
  apply SmallQuantumSl2Alg.K_mul_E_eq n k q

/--
[K_mul_F_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumSl2Concrete.lean)
-/
@[path]
private theorem K_mul_F_eq_eq
  [Field k]
  {n : ℕ}
  {q : k} :
-- imply
  K n k q * F n k q = (q²)⁻¹ • (F n k q * K n k q) := by
-- proof
  apply SmallQuantumSl2Alg.K_mul_F_eq n k q

/--
[E_mul_F_comm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumSl2Concrete.lean)
-/
@[path]
private theorem E_mul_F_comm_eq
  [Field k]
  {n : ℕ}
  {q : k} :
-- imply
  E n k q * F n k q - F n k q * E n k q = (q - q⁻¹)⁻¹ • (K n k q - K n k q ^ (n - 1)) := by
-- proof
  apply SmallQuantumSl2Alg.E_mul_F_comm n k q

/--
[K_mul_Kinv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumSl2Concrete.lean)
-/
@[path]
private theorem K_mul_Kinv_eq
  [Field k]
  {n : ℕ}
  {q : k}
-- given
  (h : n ≥ 1) :
-- imply
  K n k q * Kinv n k q = 1 := by
-- proof
  apply SmallQuantumSl2Alg.K_mul_Kinv n k q h

/--
[Kinv_mul_K](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumSl2Concrete.lean)
-/
@[path]
private theorem Kinv_mul_K_eq
  [Field k]
  {n : ℕ}
  {q : k}
-- given
  (h : n ≥ 1) :
-- imply
  Kinv n k q * K n k q = 1 := by
-- proof
  apply SmallQuantumSl2Alg.Kinv_mul_K n k q h

/--
[comul_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumSl2Concrete.lean)
-/
@[path]
private theorem comul_eq_eq
  [Field k]
  {n : ℕ}
  {q : k} [hd : SmallQuantumSl2HopfData n k q]
  {x : SmallQuantumSl2Alg n k q} :
-- imply
  comul (R := k) x = hd.comulHom x := by
-- proof
  apply x.comul_eq

/--
[counit_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumSl2Concrete.lean)
-/
@[path]
private theorem counit_eq_eq
  [Field k]
  {n : ℕ}
  {q : k} [hd : SmallQuantumSl2HopfData n k q]
  {x : SmallQuantumSl2Alg n k q} :
-- imply
  counit (R := k) x = hd.counitHom x := by
-- proof
  apply x.counit_eq

/--
[antipode_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuantumSl2Concrete.lean)
-/
@[path]
private theorem antipode_eq_eq
  [Field k]
  {n : ℕ}
  {q : k} [hd : SmallQuantumSl2HopfData n k q]
  {x : SmallQuantumSl2Alg n k q} :
-- imply
  antipode k x = hd.antipodeLin x := by
-- proof
  apply x.antipode_eq


-- created on 2026-10-23
