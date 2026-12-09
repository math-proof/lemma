import Lemma.Matrix.BandPart.of.Ge_Sub_1
import Mathlib.Analysis.Real.Hyperreal
import Syntax.LinearAlgebra.Matrix.Ones
import Syntax.LinearAlgebra.Matrix.Pow
open Hyperreal Matrix
open scoped Matrix


/--
For a rectangular all-ones matrix over the hyperreals, widening the lower band reach from `m - 1`
to `m` changes nothing when the upper reach is `0`.
-/
@[path]
private lemma main
  {m n : ℕ} :
-- imply
  (𝟙[m, n] : ℝ* ^ [m, n]).band_part m 0 =
    (𝟙[m, n] : ℝ* ^ [m, n]).band_part (m - 1) 0 := by
-- proof
  exact BandPart.of.Ge_Sub_1 (Nat.sub_le m 1)


-- created on 2026-12-09
