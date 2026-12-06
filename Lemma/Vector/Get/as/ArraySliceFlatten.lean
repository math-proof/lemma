import Notation.Logic.SEq
import Lemma.Vector.ValGet.eq.ValArraySliceFlatten
import Lemma.Vector.HEq.of.Val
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

@[path]
private lemma Fun
-- given
  (v : Fin m → Fin n → α)
  (i : Fin m) :
-- imply
  Function.SEq v[i] (v.flatten.array_slice (i * n) n) := by
-- proof
  simp only [Function.SEq]
  constructor
  .
    exact (EqMin_SubMulS m n i).symm
  .
    apply HEq.of.Val.fun
    apply ValGet.eq.ValArraySliceFlatten.fun


-- created on 2025-05-31
-- updated on 2026-12-06
