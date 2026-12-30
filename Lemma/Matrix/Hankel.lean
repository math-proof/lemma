module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.LinearAlgebra.Matrix.Hankel
open Matrix
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[hankel_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/Hankel.lean)
-/
@[path]
private lemma main
  {s : ℕ → α}
  {i j : ℕ} :
-- imply
  hankel s i j = s (i + j) :=
-- proof
  rfl


/--
[hankel_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/Hankel.lean)
-/
public abbrev Matrix.hankel_apply := @_root_.main



/--
[hankelFin_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/Hankel.lean)
-/
@[path]
private lemma hankelFin_apply_path
  {n : ℕ}
  {s : ℕ → α}
  {i j : Fin n} :
-- imply
  hankelFin n s i j = s (i + j) :=
-- proof
  rfl


-- created on 2026-10-20
-- updated on 2026-12-30