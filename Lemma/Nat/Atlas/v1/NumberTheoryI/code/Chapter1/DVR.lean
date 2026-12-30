module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open IsLocalRing Module
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[dvr_tfae](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Chapter1/DVR.lean)
-/
@[path]
private lemma main
  {R : Type*}
  [CommRing R]
  [IsDomain R]
  [IsNoetherianRing R]
  [IsLocalRing R]
-- given
  (hR : ¬IsField R) :
-- imply
  List.TFAE [IsDiscreteValuationRing R, ValuationRing R, IsDedekindDomain R, IsIntegrallyClosed R ∧ ∃! P : Ideal R, P ≠ ⊥ ∧ P.IsPrime, (maximalIdeal R).IsPrincipal, finrank (ResidueField R) (CotangentSpace R) = 1, ∀ (I : Ideal R), I ≠ ⊥ → ∃ n : ℕ, I = maximalIdeal R ^ n] :=
-- proof
  IsDiscreteValuationRing.TFAE R hR


-- created on 2026-10-23
-- updated on 2026-12-30