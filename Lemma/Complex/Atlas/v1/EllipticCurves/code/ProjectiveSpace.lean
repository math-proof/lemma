module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.EllipticCurves.code.ProjectiveSpace
open ProjectiveSpace
open scoped LinearAlgebra.Projectivization
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[coord_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ProjectiveSpace.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {k : Type*}
  [Field k]
  {P : Space n k} :
-- imply
  coord n k P ≠ 0 :=
-- proof
  Projectivization.rep_nonzero P


/--
[coord_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ProjectiveSpace.lean)
-/
public abbrev coord_ne_zero := @_root_.main


/--
[mk_eq_mk_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ProjectiveSpace.lean)
-/
@[path]
private lemma mk_eq_mk_iff_path
  {n : ℕ}
  {k : Type*}
  [Field k]
  {v w : Fin (n + 1) → k}
-- given
  (hv : v ≠ 0)
  (hw : w ≠ 0) :
-- imply
  mk n k v hv = mk n k w hw ↔ ∃ a : kˣ, a • w = v :=
-- proof
  Projectivization.mk_eq_mk_iff k v w hv hw


/--
[mk_eq_mk_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ProjectiveSpace.lean)
-/
public abbrev mk_eq_mk_iff := @_root_.mk_eq_mk_iff_path


/--
[mk_eq_mk_iff'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ProjectiveSpace.lean)
-/
@[path]
private lemma mk_eq_mk_iff'_path
  {n : ℕ}
  {k : Type*}
  [Field k]
  {v w : Fin (n + 1) → k}
-- given
  (hv : v ≠ 0)
  (hw : w ≠ 0) :
-- imply
  mk n k v hv = mk n k w hw ↔ ∃ a : k, a • w = v :=
-- proof
  Projectivization.mk_eq_mk_iff' k v w hv hw


/--
[mk_eq_mk_iff'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ProjectiveSpace.lean)
-/
public abbrev mk_eq_mk_iff' := @_root_.mk_eq_mk_iff'_path


/--
[mk_coord](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ProjectiveSpace.lean)
-/
@[path]
private lemma mk_coord_path
  {n : ℕ}
  {k : Type*}
  [Field k]
  {v : Fin (n + 1) → k}
-- given
  (hv : v ≠ 0) :
-- imply
  Projectivization.mk k (coord n k (mk n k v hv)) main = mk n k v hv :=
-- proof
  Projectivization.mk_rep (mk n k v hv)


-- created on 2026-10-23
-- updated on 2026-12-30