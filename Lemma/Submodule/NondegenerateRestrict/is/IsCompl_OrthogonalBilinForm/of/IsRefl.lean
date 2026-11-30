module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public section


@[path]
private lemma main
  [Field k]
  [AddCommGroup V]
  [Module k V]
  [FiniteDimensional k V]
  {B : LinearMap.BilinForm k V}
  {U : Submodule k V}
-- given
  (hBrefl : B.IsRefl) :
-- imply
  (B.restrict U).Nondegenerate ↔ IsCompl U (LinearMap.BilinForm.orthogonal B U) := by
-- proof
  apply B.restrict_nondegenerate_iff_isCompl_orthogonal hBrefl


-- created on 2026-10-23
-- updated on 2026-11-29
