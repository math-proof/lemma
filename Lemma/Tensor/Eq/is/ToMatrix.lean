import Lemma.Tensor.Eq.is.All_EqGetS
import Def.LinearAlgebra.Matrix.Dense
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Eq.is.ToMatrix)
- [comm](?lemma=Tensor.ToMatrix.is.Eq)
- [mp](?lemma=Tensor.ToMatrix.of.Eq)
- [mpr](?lemma=Tensor.Eq.of.ToMatrix)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (A B : Tensor α [m, n]) :
-- imply
  A = B ↔ A.toMatrix = B.toMatrix := by
-- proof
  constructor
  ·
    intro h
    apply congrArg Tensor.toMatrix h
  ·
    intro h
    apply Tensor.Eq.of.All_EqGetS.fin
    intro i
    apply Tensor.Eq.of.All_EqGetS.fin
    intro j
    apply congrFun (congrFun h i) j

@[path, comm, mp, mpr]
private lemma ndarray
-- given
  (A B : NDArray α [m, n]) :
-- imply
  A = B ↔ A.toMatrix = B.toMatrix := by
-- proof
  constructor
  ·
    intro h
    apply congrArg NDArray.toMatrix h
  ·
    intro h
    apply ndarray_data_injective
    funext k
    have hk_lt : k.val < m * n := by simpa [List.prod_cons] using k.isLt
    have hn : 0 < n := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le k.val) hk_lt)
    have hi : k.val / n < m := by
      apply Nat.div_lt_of_lt_mul
      rwa [Nat.mul_comm]
    have hj : k.val % n < n := Nat.mod_lt _ hn
    have h' := congrFun (congrFun h ⟨k.val / n, hi⟩) ⟨k.val % n, hj⟩
    simp only [NDArray.toMatrix] at h'
    have h'' := congrFun (congrArg (fun z : NDArray α [] => z.data) h') ⟨0, Nat.zero_lt_one⟩
    simpa only [Nat.mul_comm (k.val / n) n, Nat.div_add_mod] using h''


-- created on 2026-09-05
-- updated on 2026-12-20
