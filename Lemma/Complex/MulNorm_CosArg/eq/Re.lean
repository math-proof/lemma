import Notation.Analysis.Complex.Complexes
import Def.Analysis.SpecialFunctions.Trigonometric.Part2
import Initialize.Tactic.Attr.Basic
open Complex


/--
attribute generated:
- [path](?lemma=Complex.MulNorm_CosArg.eq.Re)
- [comm](?lemma=Complex.MulNorm_CosArg.eq.Re)
-/
@[path, comm]
private lemma main
  {z : ℂ} :
-- imply
  ‖z‖ * Real.cos (arg z) = re z :=
-- proof
  Complex.norm_mul_cos_arg z


-- created on 2018-06-13
-- updated on 2026-10-26
