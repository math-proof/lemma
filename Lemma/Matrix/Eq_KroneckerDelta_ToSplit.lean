import Lemma.Matrix.Interleave.eq.KroneckerDelta_ToSplit
import Mathlib
open Fin Matrix


/--
Entrywise form of the transpose of the even/odd gather: `(d.interleave)ᵀ i k` is
the Kronecker delta of `k` and `i.toSplit`.
-/
@[path]
private lemma main
  [NatCast α]
  {d : ℕ}
-- given
  (i k : Fin (d + d)) :
-- imply
  (d.interleave (α := α))ᵀ i k = (KroneckerDelta (k : ℕ) (i.toSplit : ℕ) : α) := by
-- proof
  rw [Matrix.transpose_apply, Interleave.eq.KroneckerDelta_ToSplit]


-- created on 2026-11-29
-- updated on 2026-12-11
