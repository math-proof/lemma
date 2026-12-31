import Notation.Logic.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.SEq
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Def.Tensor.Tensor_AppendRotate_1Drop.Nat
import Def.Tensor.Tensor_Swap_SubLength_2Sub_1
open List


/--
attribute generated:
- [path](?lemma=Tensor.SEqPermute)
- [comm](?lemma=Tensor.SEq_Permute)
- [cast](?lemma=Tensor.Permute.eq.Cast)
- [subst 0](?lemma=Tensor.SEqPermute.of.Eq_0)
-/
@[path, comm, cast, subst 0]
private lemma main
-- given
  (X : Tensor α s)
  (i : Fin s.length) :
-- imply
  X.permute i 0 ≃ X := by
-- proof
  constructor
  ·
    rw [EqPermute]
  ·
    unfold Tensor.permute
    split_ifs <;>
      simp

@[path, comm, cast, subst 0]
private lemma ndarray
-- given
  (X : NDArray α s)
  (i : Fin s.length) :
-- imply
  SEq (Vector := fun shape => NDArray α shape) (X.permute i 0) X := by
-- proof
  constructor
  ·
    rw [EqPermute]
  ·
    unfold NDArray.permute
    split_ifs <;>
      simp


-- created on 2025-07-14
-- updated on 2026-12-11
