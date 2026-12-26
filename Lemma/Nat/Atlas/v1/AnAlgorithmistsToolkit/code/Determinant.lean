module
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[det_leibniz_column](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/Determinant.lean)
-/
@[path]
private lemma main
  [DecidableEq n]
  [Fintype n]
  [CommRing R]
  {M : Matrix n n R} :
-- imply
  M.det = ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℤ) • ∏ i, M i (σ i) := by
-- proof
  rw [← Matrix.det_transpose, Matrix.det_apply]
  congr 1

/--
[det_leibniz_column](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/Determinant.lean)
-/
public abbrev Determinant.det_leibniz_column := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-26
