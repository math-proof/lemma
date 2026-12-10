module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.PrimeSupport
open Nat


/--
[samePrimeSupport_refl](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimeSupport.lean)
-/
@[path]
private lemma samePrimeSupport_refl
  {a : ℕ} :
-- imply
  SamePrimeSupport a a :=
-- proof
  fun _ _ => Iff.rfl

/--
[SamePrimeSupport.symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimeSupport.lean)
-/
@[path]
private lemma samePrimeSupport_symm
  {a b : ℕ}
-- given
  (h : SamePrimeSupport a b) :
-- imply
  SamePrimeSupport b a :=
-- proof
  fun p hp => Iff.symm (h p hp)

/--
[SamePrimeSupport.trans](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimeSupport.lean)
-/
@[path]
private lemma main
  {a b c : ℕ}
-- given
  (h0 : SamePrimeSupport a b)
  (h1 : SamePrimeSupport b c) :
-- imply
  SamePrimeSupport a c :=
-- proof
  fun p hp => (h0 p hp).trans (h1 p hp)


-- created on 2026-10-20
-- updated on 2026-12-10
