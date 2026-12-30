import Instance.Coe.Tensor.Tensor_Cons
import Instance.Coe.Function_Matrix_Fin.Tensor
import Instance.Coe.Matrix_Fin.Tensor
import Instance.Coe.Tensor.Tensor
import Instance.Add.Tensor
import Def.Tensor.Tensor
import Def.FunctionFin_Tensor.Tensor_Cons
import Syntax.Term.Pow_Prod
import Syntax.Term.Stack
import Initialize.Tactic.Attr.Basic
open Matrix


private lemma finProdFinEquiv_val {m n : ℕ}
-- given
  (i : Fin m) (j : Fin n) :
-- imply
  (finProdFinEquiv (i, j)).val = j.val + n * i.val :=
-- proof
  rfl

private lemma equivFin_rank3 {b m n : ℕ}
-- given
  (i : Fin b) (j : Fin m) (k : Fin n) :
-- imply
  ([b, m, n].equivFin (i, j, k, PUnit.unit)).val = i.val * (m * n) + (j.val * n + k.val) := by
-- proof
  have hk : ([n].equivFin (k, PUnit.unit)).val = k.val := by
    conv_lhs => unfold List.equivFin
    erw [Equiv.trans_apply, Equiv.prodCongr_apply]
    dsimp
    change (([].equivFin PUnit.unit).val + 1 * k.val) = k.val
    simp [List.equivFin]
  have hm : ([m, n].equivFin (j, k, PUnit.unit)).val = j.val * n + k.val := by
    conv_lhs => unfold List.equivFin
    erw [Equiv.trans_apply, Equiv.prodCongr_apply]
    dsimp
    erw [finProdFinEquiv_val, hk]
    ring
  conv_lhs => unfold List.equivFin
  erw [Equiv.trans_apply, Equiv.prodCongr_apply]
  dsimp
  erw [finProdFinEquiv_val, hm]
  ring

private lemma broadcast_data {b m n : ℕ}
-- given
  (A : α ^ (m × n)) (x : [b, m, n].Size) :
-- imply
  ([_:b][j:m][k:n]{ data := fun _ ↦ A j k }).toTorch.data x =
    A x.2.1 x.2.2.1 := by
-- proof
  obtain ⟨i, j, k, u⟩ := x
  cases u
  simp [NDArray.toTorch, NDArray.Stack, NDArray.OfVector, Function.flatten, Function.map]
  apply congr (congrArg A ?_) ?_
  ·
    apply Fin.ext
    simp [Fin.divNat, Fin.modNat]
    have hval := equivFin_rank3 i j k
    erw [hval]
    have hn : k.val < n := k.isLt
    have hj : j.val < m := j.isLt
    rw [Nat.add_comm, Nat.mul_comm i.val, Nat.add_mul_mod_self_left]
    have hjn : j.val * n + k.val < m * n := calc
      _ < j.val * n + n := Nat.add_lt_add_left hn _
      _ = (j.val + 1) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
    rw [Nat.mod_eq_of_lt hjn, Nat.add_comm, Nat.mul_comm j.val, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hn)]
    simp [Nat.div_eq_of_lt hn]
  ·
    apply Fin.ext
    simp [Fin.modNat]
    erw [equivFin_rank3 i j k]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod_left]
    simp [Nat.mod_eq_of_lt k.isLt]

/-- Broadcasting a matrix over a batch adds it to every matrix in that batch. -/
@[path]
private lemma main
  [Add α]
  {b m n : ℕ}
-- given
  (A : α ^ (m × n))
  (B : Fin b → α ^ (m × n)) :
-- imply
  ((A : Torch.Tensor α [m, n]) : α ^ (b × m × n)) + (B : α ^ (b × m × n)) =
    ((fun i : Fin b => A + B[i]) : α ^ (b × m × n)) :=
-- proof
  rfl

/-- The same batch addition holds when the matrix is coerced directly to a rank-three tensor. -/
@[path]
private lemma batch
  [Add α]
  {b m n : ℕ}
-- given
  (A : α ^ (m × n))
  (B : Fin b → α ^ (m × n)) :
-- imply
  (A : α ^ (b × m × n)) + (B : α ^ (b × m × n)) =
    ((fun i : Fin b => A + B[i]) : α ^ (b × m × n)) := by
-- proof
  refine congrArg (Torch.Tensor.mk (α := α) (s := [b, m, n])) ?_
  funext x
  simp [Function.Stack]
  erw [broadcast_data]


-- created on 2026-12-28
-- updated on 2026-12-30
