module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.EllipticCurves.code.ProjectiveVariety
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open MvPolynomial Set


/--
[mem_projectiveZeroLocus_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ProjectiveVariety.lean)
-/
@[path]
private lemma main
  [Field k]
  [Field K]
  [Algebra k K]
  {S : Set (MvPolynomial σ k)}
  {P : Projectivization K (σ → K)} :
-- imply
  P ∈ projectiveZeroLocus k K S ↔ ∀ p ∈ S, aeval P.rep p = 0 :=
-- proof
  Iff.rfl

/--
[mem_projectiveZeroLocus_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ProjectiveVariety.lean)
-/
public abbrev mem_projectiveZeroLocus_iff := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-26
