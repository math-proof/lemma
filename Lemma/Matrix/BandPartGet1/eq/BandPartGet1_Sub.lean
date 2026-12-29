import Lemma.Matrix.BandPart.of.Ge_Sub_1
import Mathlib.Analysis.Real.Hyperreal
import Syntax.LinearAlgebra.Matrix.Ones
import Syntax.Term.Pow_Prod
open Hyperreal Matrix
open scoped Matrix


/--
For a rectangular all-ones matrix over the hyperreals, a lower reach of `m` covers every row,
so the band is exactly the lower triangle.
-/
@[path]
private lemma main
  {m n : ℕ} :
-- imply
  (𝟙[m, n] : ℝ* ^ (m × n)).band_part m 0 =
    (𝟙[m, n] : ℝ* ^ (m × n)).tril :=
-- proof
  BandPart.of.Ge_Sub_1 (m.sub_le 1)


-- created on 2026-12-09
-- updated on 2026-12-25
