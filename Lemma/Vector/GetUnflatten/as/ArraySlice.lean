import Notation.Logic.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.SEq
import Lemma.Vector.ValGetUnflatten.eq.ValArraySlice
import Lemma.Vector.HEq.of.Val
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

@[path, cast]
private lemma Fun
-- given
  (v : Fin (m * n) → α)
  (i : Fin m) :
-- imply
  SEq (Vector := fun k => Fin k → α) v.unflatten[i] (v.array_slice (i * n) n) := by
-- proof
  simp only [SEq]
  constructor
  .
    exact (EqMin_SubMulS n i).symm
  .
    apply HEq.of.Val.fun
    apply ValGetUnflatten.eq.ValArraySlice.fun


-- created on 2025-05-31
-- updated on 2026-12-12
