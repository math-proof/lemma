module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.Fourier.PrincipalMinor
open Fourier
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[principalMinorMatrix_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Fourier/PrincipalMinor.lean)
-/
@[path]
private lemma main
  [CommRing R]
  (M : ℕ)
  (root : RootData M R)
  (S : Finset (ZMod M))
  (i j : S) :
-- imply
  principalMinorMatrix M root S i j = root.zeta ^ (i.val * j.val).val := by
-- proof
  simp [principalMinorMatrix]


/--
[principalMinorMatrix_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Fourier/PrincipalMinor.lean)
-/
public abbrev Fourier.principalMinorMatrix_apply := @_root_.main

/--
[principalMinorDet_singleton](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Fourier/PrincipalMinor.lean)
-/
@[path]
private lemma principalMinorDet_singleton_path
  [CommRing R]
  (M : ℕ)
  (root : RootData M R)
  (a : ZMod M) :
-- imply
  principalMinorDet M root {a} = root.zeta ^ (a * a).val := by
-- proof
  simp [principalMinorDet, main]


/--
[principalMinorDet_singleton](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Fourier/PrincipalMinor.lean)
-/
public abbrev Fourier.principalMinorDet_singleton := @_root_.principalMinorDet_singleton_path


/--
[principalMinorDet_empty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Fourier/PrincipalMinor.lean)
-/
@[path]
private lemma principalMinorDet_empty_path
  [CommRing R]
  {M : ℕ}
  {root : RootData M R} :
-- imply
  principalMinorDet M root ∅ = 1 := by
-- proof
  simp [principalMinorDet]


-- created on 2026-10-20
-- updated on 2026-12-30