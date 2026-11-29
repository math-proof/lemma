import Lemma.Matrix.Interleave.eq.KroneckerDelta_ToSplit
import Mathlib
open Fin Matrix


/--
Entrywise form of the transpose of the even/odd gather: `(interleave d)ᵀ i k` is
the Kronecker delta of `k` and `i.toSplit`.
-/
@[path]
private lemma main
  {d : ℕ}
-- given
  (i k : Fin (d + d)) :
-- imply
  (Matrix.interleave d)ᵀ i k = (KroneckerDelta (k : ℕ) (i.toSplit : ℕ) : ℝ) := by
-- proof
  rw [Matrix.transpose_apply, Interleave.eq.KroneckerDelta_ToSplit]


-- created on 2026-11-29
