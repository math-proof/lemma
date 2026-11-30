module
public import Initialize.Tactic.Attr.Basic
public import Def.Analysis.Real.Limits.Basic
open ArchimedeanClass
public section


@[path]
private lemma main
  [LinearOrder K] [Field K] [IsOrderedRing K]
-- given
  (x : K) :
-- imply
  stdPart x⁻¹ = (stdPart x)⁻¹ := by
-- proof
  apply ArchimedeanClass.stdPart_inv x


-- created on 2025-12-09
-- updated on 2026-11-29
