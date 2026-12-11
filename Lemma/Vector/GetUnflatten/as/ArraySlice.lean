import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Lemma.Vector.ValGetUnflatten.eq.ValArraySlice
import Lemma.Vector.HEq.of.Val
import Instance.HEqual.FunctionFin.FunctionFin
open Vector Nat


/--
attribute generated:
- [path](?lemma=Vector.GetUnflatten.as.ArraySlice)
- [comm](?lemma=Vector.ArraySlice.as.GetUnflatten)
- [cast](?lemma=Vector.GetUnflatten.eq.Cast_ArraySlice)
-/
@[path, comm, cast]
private lemma main
-- given
  (v : List.Vector α (m * n))
  (i : Fin m) :
-- imply
  v.unflatten[i] ≃ v.array_slice (i * n) n := by
-- proof
  simp [SEq]
  constructor
  .
    apply Le_SubMulS
  .
    apply HEq.of.Val
    apply ValGetUnflatten.eq.ValArraySlice

@[path]
private lemma Fun
-- given
  (v : Fin (m * n) → α)
  (i : Fin m) :
-- imply
  v.unflatten[i] ＝ v.array_slice (i * n) n := by
-- proof
  unfold HEqual.hEqual instHEqualFinFun
  constructor
  .
    exact (EqMin_SubMulS n i).symm
  .
    apply HEq.of.Val.fun
    apply ValGetUnflatten.eq.ValArraySlice.fun


-- created on 2025-05-31
-- updated on 2026-12-03
