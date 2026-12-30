module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.LinearAlgebra.Matrix.OrdinaryRiordanPascalLikeMatrix
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[ordinaryRiordanPascalLikeMatrix_def](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/OrdinaryRiordanPascalLikeMatrix.lean)
-/
@[path]
private lemma main
  {n k : ℕ}
  {r : ℤ} :
-- imply
  ordinaryRiordanPascalLikeMatrix n k r =
      Finset.sum (Finset.range (k + 1)) fun j =>
        (k.choose j : ℤ) * ((n - j).choose k : ℤ) * r ^ j :=
-- proof
  rfl


-- created on 2026-10-20
-- updated on 2026-12-30