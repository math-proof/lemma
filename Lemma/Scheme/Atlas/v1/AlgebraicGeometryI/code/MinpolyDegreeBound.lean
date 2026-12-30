module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open Polynomial IntermediateField Module
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[minpoly_natDegree_le_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/MinpolyDegreeBound.lean)
-/
@[path]
private lemma main
  [Field K]
  [Field L]
  [Algebra K L]
  {α : L}
  [FiniteDimensional K L] :
-- imply
  (minpoly K α).natDegree ≤ finrank K L :=
-- proof
  minpoly.natDegree_le α


/--
[minpoly_natDegree_le_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/MinpolyDegreeBound.lean)
-/
public abbrev minpoly_natDegree_le_finrank := @_root_.main

/--
[minpoly_degree_le_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/MinpolyDegreeBound.lean)
-/
@[path]
private lemma minpoly_degree_le_finrank_path
  [Field K]
  [Field L]
  [Algebra K L]
  {α : L}
  [FiniteDimensional K L] :
-- imply
  (minpoly K α).degree ≤ ↑(finrank K L) :=
-- proof
  minpoly.degree_le α


/--
[minpoly_degree_le_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/MinpolyDegreeBound.lean)
-/
public abbrev minpoly_degree_le_finrank := @_root_.minpoly_degree_le_finrank_path

/--
[minpoly_natDegree_dvd_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/MinpolyDegreeBound.lean)
-/
@[path]
private lemma minpoly_natDegree_dvd_finrank_path
  [Field K]
  [Field L]
  [Algebra K L]
  {α : L}
  [FiniteDimensional K L] :
-- imply
  (minpoly K α).natDegree ∣ finrank K L :=
-- proof
  minpoly.degree_dvd (IsIntegral.of_finite K α)


-- created on 2026-10-23
-- updated on 2026-12-30