module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary
open MathlibExt.NumberTheory.RothAuxiliary
open Polynomial
public section


@[path]
private lemma main
  {k : ℕ} [Field K]
  (f : Fin k → K[X])
  {s t : ℕ}
-- given
  (hst : s ≤ t) :
-- imply
  rothPolyJetRows f s ⊆ rothPolyJetRows f t := by
-- proof
  rintro v ⟨n, hn, rfl⟩
  refine ⟨n, hn.trans hst, rfl⟩


-- created on 2026-10-21
-- updated on 2026-11-29
