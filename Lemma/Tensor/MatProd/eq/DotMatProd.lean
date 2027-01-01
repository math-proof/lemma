import Lemma.Tensor.Mul
import Lemma.Tensor.GetEye.eq.Delta
import Instance.Coe.Matrix_Fin.Tensor
import Instance.Coe.Tensor.Matrix_Fin
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.ListNat.ListNat.ListNat
import Lean
import Instance.Data.Tensor.Tensor
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.Stack.Unexpander
import Def.Tensor.Unexpander
import Instance.LinearAlgebra.Matrix.Matmul
import Notation.Data.Dot
import Def.Function_Matrix_Fin.Matrix_Fin
import Lemma.Tensor.GetDot.eq.Sum_MulGetS
import Lemma.Tensor.EqGetStack
import Lemma.Tensor.Eq.is.Item
import Lemma.Tensor.Eq.is.All_EqGetS
import Lemma.Tensor.ItemMul.eq.MulItemS
import Lemma.Vector.GetAdd.eq.AddGetS
import Mathlib.Data.Matrix.Mul
import Syntax.Term.Pow_Prod
import Def.Tensor.Tensor.Nat
open Tensor Vector
set_option maxHeartbeats 500000


private lemma entry {m : ℕ}
-- given
  (A : α ^ (m × m)) (i j : Fin m) :
-- imply
  (A : Tensor α [m, m])[i][j].item = A i j :=
-- proof
  congrArg Tensor.item ((congrArg (fun v : Tensor α [m] => v[j])
    (EqGetStack.fin (fun p : Fin m => [q < m] (A p q : Tensor α [])) i)).trans
    (EqGetStack.fin (fun q : Fin m => (A i q : Tensor α [])) j))

private lemma product
  [Semiring α]
  {m : ℕ}
-- given
  (A : α ^ (m × m)) (B : Tensor α [m, m]) :
-- imply
  (↑(A * (B : α ^ (m × m))) : Tensor α [m, m]) = (A : Tensor α [m, m]) ⬝ᵥ B := by
-- proof
  apply Tensor.Eq.of.All_EqGetS
  intro i
  apply Tensor.Eq.of.All_EqGetS
  intro j
  apply Eq.of.Item
  let C : α ^ (m × m) := B
  refine (entry (A * C) i j).trans ?_
  refine Matrix.mul_apply.trans ?_
  refine Eq.trans ?_ (congrArg Tensor.item (GetDot.eq.Sum_MulGetS (A : Tensor α [m, m]) B i j)).symm
  let φ : Tensor α [] →+ α := {
    toFun := Tensor.item
    map_zero' := rfl
    map_add' := fun x y => Vector.GetAdd.eq.AddGetS.fin x.data y.data ⟨0, by simp⟩
  }
  refine Eq.trans ?_ (map_sum φ _ _).symm
  apply Finset.sum_congr rfl
  intro t _
  refine Eq.trans ?_ (congrArg φ (Tensor.Mul (A : Tensor α [m, m])[i][t] B[t][j])).symm
  refine Eq.trans ?_ (ItemMul.eq.MulItemS (A : Tensor α [m, m])[i][t] B[t][j]).symm
  exact congrArg (fun x => x * C t j) (entry A i t).symm

private lemma entry_nd {m : ℕ}
-- given
  (A : α ^ (m × m)) (i j : Fin m) :
-- imply
  (A : NDArray α [m, m])[i][j].item = A i j :=
-- proof
  congrArg NDArray.item ((congrArg (fun v : NDArray α [m] => v[j])
    (EqGetStack.ndarray (fun p : Fin m => [q : m] (A p q : NDArray α [])) i)).trans
    (EqGetStack.ndarray (fun q : Fin m => (A i q : NDArray α [])) j))

private lemma product_nd
  [Semiring α]
  {m : ℕ}
-- given
  (A : α ^ (m × m)) (B : NDArray α [m, m]) :
-- imply
  (↑(A * (B : α ^ (m × m))) : NDArray α [m, m]) = (A : NDArray α [m, m]) ⬝ᵥ B := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro i
  apply Eq.of.All_EqGetS.ndarray
  intro j
  apply Eq.of.Item.ndarray
  let C : α ^ (m × m) := B
  refine (entry_nd (A * C) i j).trans ?_
  refine Matrix.mul_apply.trans ?_
  refine Eq.trans ?_ (congrArg NDArray.item (GetDot.eq.Sum_MulGetS.ndarray (A : NDArray α [m, m]) B i j)).symm
  let φ : NDArray α [] →+ α := {
    toFun := NDArray.item
    map_zero' := rfl
    map_add' := fun _ _ => rfl
  }
  refine Eq.trans ?_ (map_sum φ _ _).symm
  apply Finset.sum_congr rfl
  intro t _
  refine Eq.trans ?_ (ItemMul.eq.MulItemS.ndarray (A : NDArray α [m, m])[i][t] B[t][j]).symm
  exact congrArg (fun x => x * C t j) (entry_nd A i t).symm

/--
attribute generated:
- [path](?lemma=Tensor.MatProd.eq.DotMatProd)
- [comm](?lemma=Tensor.DotMatProd.eq.MatProd)
-/
@[path, comm]
private lemma main
  [Semiring α]
  {m n : ℕ}
  {f : Fin n.succ → Tensor α [m, m]} :
-- imply
  (Function.matProd (n := m) (α := α) (m := n.succ) (fun i => f[i]) : Tensor α [m, m]) =
    (Function.matProd (n := m) (α := α) (m := n) (fun i => f[i.castSucc]) : Tensor α [m, m]) ⬝ᵥ f[Fin.last n] := by
-- proof
  rw [Function.matProd]
  exact product _ _

@[path]
private lemma zero
  [Semiring α] [CharZero α]
  {m : ℕ}
-- given
  (f : Fin 0 → Tensor α [m, m]) :
-- imply
  (Function.matProd (n := m) (α := α) (m := 0) (fun i => f[i]) : Tensor α [m, m]) = Tensor.eye m := by
-- proof
  rw [Function.matProd]
  apply Tensor.Eq.of.All_EqGetS
  intro i
  apply Tensor.Eq.of.All_EqGetS
  intro j
  apply Eq.of.Item
  refine (entry 1 i j).trans ?_
  refine Eq.trans ?_ (congrArg Tensor.item (GetEye.eq.Delta.fin (α := α) i j)).symm
  rw [Matrix.one_apply]
  change _ = ((i = j : Bool).toNat : α)
  by_cases h : i = j <;> simp [h]

@[path, comm]
private lemma ndarray
  [Semiring α]
  {m n : ℕ}
  {f : Fin n.succ → NDArray α [m, m]} :
-- imply
  (Function.matProd (n := m) (α := α) (m := n.succ) (fun i => f[i]) : NDArray α [m, m]) =
    (Function.matProd (n := m) (α := α) (m := n) (fun i => f[i.castSucc]) : NDArray α [m, m]) ⬝ᵥ f[Fin.last n] := by
-- proof
  rw [Function.matProd]
  exact product_nd _ _

@[path]
private lemma zero_nd
  [Semiring α] [CharZero α]
  {m : ℕ}
-- given
  (f : Fin 0 → NDArray α [m, m]) :
-- imply
  (Function.matProd (n := m) (α := α) (m := 0) (fun i => f[i]) : NDArray α [m, m]) = NDArray.eye m := by
-- proof
  rw [Function.matProd]
  apply Eq.of.All_EqGetS.ndarray
  intro i
  apply Eq.of.All_EqGetS.ndarray
  intro j
  apply Eq.of.Item.ndarray
  refine (entry_nd 1 i j).trans ?_
  refine Eq.trans ?_ (congrArg NDArray.item (GetEye.eq.Delta.ndarray (α := α) i j)).symm
  rw [Matrix.one_apply]
  change _ = ((i = j : Bool).toNat : α)
  by_cases h : i = j <;> simp [h]


-- created on 2020-08-29
-- updated on 2026-12-29
