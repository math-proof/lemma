module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open Matrix Polynomial
open Module
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[eigenvalue_iff_root_charPoly](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/Eigenvalues.lean)
-/
@[path]
private lemma main
  [Fintype n]
  [DecidableEq n]
  [Field F]
  {A : Matrix n n F}
  {μ : F} :
-- imply
  μ ∈ spectrum F A ↔ (Matrix.charpoly A).IsRoot μ :=
-- proof
  Matrix.mem_spectrum_iff_isRoot_charpoly
open Module


/--
[eigenvalue_iff_root_charPoly](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/Eigenvalues.lean)
-/
public abbrev Eigenvalues.eigenvalue_iff_root_charPoly := @_root_.main



/--
[eigenvectors_linearIndependent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/Eigenvalues.lean)
-/
@[path]
private lemma eigenvectors_linearIndependent_path
  [Fintype n]
  [DecidableEq n]
  [Field F]
  [CommRing R]
  [IsDomain R]
  [AddCommGroup M]
  [Module R M]
  [IsTorsionFree R M]
  {f : End R M}
  {μ : ι → R}
  {v : ι → M}
-- given
  (hμ : Function.Injective μ)
  (h_eigenvec : ∀ i, f.HasEigenvector (μ i) (v i)) :
-- imply
  LinearIndependent R v :=
-- proof
  f.eigenvectors_linearIndependent' μ hμ v h_eigenvec


-- created on 2026-10-23
-- updated on 2026-12-30