module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.EllipticCurves.code.IdealNorm
open IdealNorm
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[idealNorm_eq_card_quotient](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IdealNorm.lean)
-/
@[path]
private lemma main
  [CommRing 𝒪]
  {𝔞 : Ideal 𝒪} :
-- imply
  idealNorm 𝔞 = Nat.card (𝒪 ⧸ 𝔞) :=
-- proof
  Submodule.cardQuot_apply 𝔞


/--
[idealNorm_eq_card_quotient](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IdealNorm.lean)
-/
public abbrev idealNorm_eq_card_quotient := @_root_.main


/--
[idealNorm_top](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IdealNorm.lean)
-/
@[path]
private lemma idealNorm_top_path
  [CommRing 𝒪] :
-- imply
  idealNorm (⊤ : Ideal 𝒪) = 1 :=
-- proof
  Submodule.cardQuot_top 𝒪 𝒪


/--
[idealNorm_top](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IdealNorm.lean)
-/
public abbrev idealNorm_top := @_root_.idealNorm_top_path


/--
[idealNorm_bot](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IdealNorm.lean)
-/
@[path]
private lemma idealNorm_bot_path
  [CommRing 𝒪]
  [Infinite 𝒪] :
-- imply
  idealNorm (⊥ : Ideal 𝒪) = 0 :=
-- proof
  Submodule.cardQuot_bot 𝒪 𝒪


/--
[idealNorm_bot](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IdealNorm.lean)
-/
public abbrev idealNorm_bot := @_root_.idealNorm_bot_path


/--
[idealNorm_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IdealNorm.lean)
-/
@[path]
private lemma idealNorm_pos_path
  [CommRing 𝒪]
  [IsDomain 𝒪]
  [Module.Free ℤ 𝒪]
  [Module.Finite ℤ 𝒪]
  {𝔞 : Ideal 𝒪}
-- given
  (h : 𝔞 ≠ ⊥) :
-- imply
  0 < idealNorm 𝔞 := by
-- proof
  rw [idealNorm, Submodule.cardQuot_apply, Nat.pos_iff_ne_zero, Nat.card_ne_zero]
  exact ⟨⟨Ideal.Quotient.mk 𝔞 0⟩, Ideal.finiteQuotientOfFreeOfNeBot 𝔞 h⟩


/--
[idealNorm_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IdealNorm.lean)
-/
public abbrev idealNorm_pos := @_root_.idealNorm_pos_path


/--
[idealNorm_eq_absNorm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IdealNorm.lean)
-/
@[path]
private lemma idealNorm_eq_absNorm_path
  [CommRing 𝒪]
  [IsDedekindDomain 𝒪]
  [Module.Free ℤ 𝒪]
  [Infinite 𝒪]
  {𝔞 : Ideal 𝒪} :
-- imply
  Ideal.absNorm 𝔞 = idealNorm 𝔞 :=
-- proof
  Ideal.absNorm_apply 𝔞


-- created on 2026-10-23
-- updated on 2026-12-30