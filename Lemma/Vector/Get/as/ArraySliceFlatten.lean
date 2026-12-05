import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Lemma.Vector.ValGet.eq.ValArraySliceFlatten
import Lemma.Vector.HEq.of.Val
import Theorem.Nat.Le_SubMulS
open Vector Nat


@[path]
private lemma main
-- given
  (v : List.Vector (List.Vector α n) m)
  (i : Fin m) :
-- imply
  v[i] ≃ v.flatten.array_slice (i * n) n := by
-- proof
  simp [SEq]
  constructor
  .
    apply Le_SubMulS
  .
    apply HEq.of.Val
    apply ValGet.eq.ValArraySliceFlatten


-- created on 2025-05-31
-- updated on 2026-11-20
