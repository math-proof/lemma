module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.LinearAlgebra.PerfectPairing.DualBasis
open Module
open LinearMap.IsPerfPair
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[dualBasis_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/PerfectPairing/DualBasis.lean)
-/
@[path]
private lemma main
  [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [DecidableEq ι] [Finite ι]
  {B : M →ₗ[A] N →ₗ[A] A} [B.IsPerfPair]
  {b : Basis ι A N}
  {i j : ι} :
-- imply
  B (dualBasis B b i) (b j) = if j = i then 1 else 0 := by
-- proof
  rw [dualBasis, Basis.map_apply, ← LinearMap.toPerfPair_apply,
    LinearEquiv.apply_symm_apply, Basis.dualBasis_apply_self]


/--
[dualBasis_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/PerfectPairing/DualBasis.lean)
-/
public abbrev LinearMap.IsPerfPair.dualBasis_apply := @_root_.main


/--
[eq_dualBasis_of](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/PerfectPairing/DualBasis.lean)
-/
@[path]
private lemma eq_dualBasis_of_path
  [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [DecidableEq ι] [Finite ι]
  {B : M →ₗ[A] N →ₗ[A] A} [B.IsPerfPair]
  {b : Basis ι A N}
  {b' : Basis ι A M}
-- given
  (h : ∀ i j, B (b' i) (b j) = if j = i then 1 else 0) :
-- imply
  b' = dualBasis B b := by
-- proof
  refine Basis.eq_of_apply_eq fun i => ?_
  have key : B.toPerfPair (b' i) = b.dualBasis i := by
    apply b.ext
    intro j
    rw [LinearMap.toPerfPair_apply, h i j, b.dualBasis_apply_self]
  calc b' i = B.toPerfPair.symm (B.toPerfPair (b' i)) :=
    (B.toPerfPair.symm_apply_apply (b' i)).symm
    _ = B.toPerfPair.symm (b.dualBasis i) := by rw [key]
    _ = dualBasis B b i := by simp only [dualBasis, Basis.map_apply]


/--
[eq_dualBasis_of](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/PerfectPairing/DualBasis.lean)
-/
public abbrev LinearMap.IsPerfPair.eq_dualBasis_of := @_root_.eq_dualBasis_of_path


/--
[exists_dualBasis](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/PerfectPairing/DualBasis.lean)
-/
@[path]
private lemma exists_dualBasis_path
  [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [DecidableEq ι] [Finite ι]
  {B : M →ₗ[A] N →ₗ[A] A} [B.IsPerfPair]
  {b : Basis ι A N} :
-- imply
  ∃ b' : Basis ι A M, ∀ i j, B (b' i) (b j) = if j = i then 1 else 0 :=
-- proof
  ⟨dualBasis B b, fun i j => main (i := i) (j := j)⟩


/--
[exists_dualBasis](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/PerfectPairing/DualBasis.lean)
-/
public abbrev LinearMap.IsPerfPair.exists_dualBasis := @_root_.exists_dualBasis_path


/--
[existsUnique_dualBasis](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/PerfectPairing/DualBasis.lean)
-/
@[path]
private lemma existsUnique_dualBasis_path
  [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [DecidableEq ι] [Finite ι]
  {B : M →ₗ[A] N →ₗ[A] A} [B.IsPerfPair]
  {b : Basis ι A N} :
-- imply
  ∃! b' : Basis ι A M, ∀ i j, B (b' i) (b j) = if j = i then 1 else 0 := by
-- proof
  refine ⟨dualBasis B b, fun i j => main (i := i) (j := j), fun b' hb' => ?_⟩
  exact eq_dualBasis_of_path hb'


-- created on 2026-10-20
-- updated on 2026-12-30