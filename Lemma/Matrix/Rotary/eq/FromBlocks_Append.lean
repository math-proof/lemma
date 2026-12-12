import Lemma.Matrix.Rotary.eq.VstackHstackSSMulS_1
import Syntax.LinearAlgebra.Matrix.Pow
import Mathlib.Data.Matrix.Block
import Mathlib.Logic.Equiv.Fin.Basic
open Fin Matrix Real


/--
The planar rotary matrix with row frequencies `θ_r` and column frequencies `θ_c`.

Writing `d_r`, `d_c` for the two frequency counts and `d = d_r + d_c`, the angle vector is
`Fin.append θ_r θ_c : Fin d → ℝ`. The two hstack rows are the two halves of the rotated vector;
their horizontal blocks are scaled identity matrices.
-/
@[path]
private lemma main
  {d_r d_c : ℕ}
-- given
  (θ_r : Fin d_r → ℝ)
  (θ_c : Fin d_c → ℝ) :
-- imply
  let θ := Fin.append θ_r θ_c
  θ.rotary =
    Matrix.vstack
      (Matrix.hstack (θ.cos • (1 : ℝ ^ [(d_r + d_c), (d_r + d_c)])) (-θ.sin • 1))
      (Matrix.hstack (θ.sin • 1) (θ.cos • 1)) := by
-- proof
  intro θ
  exact Rotary.eq.VstackHstackSSMulS_1 θ


-- created on 2026-12-12
