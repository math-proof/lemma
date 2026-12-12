module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.Padics.MoritaGamma
open MetaMathlibExt


/--
[moritaGammaNat_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/MoritaGamma.lean)
-/
@[path]
private lemma main
  {p : ℕ} [Fact p.Prime] :
-- imply
  moritaGammaNat p 0 = 1 := by
-- proof
  simp [moritaGammaNat]

/--
[IsMoritaPadicGamma.zero_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/MoritaGamma.lean)
-/
@[path]
private lemma zero_eq
  {p : ℕ} [Fact p.Prime]
  {Γ : C(PadicInt p, PadicInt p)}
-- given
  (hΓ : IsMoritaPadicGamma p Γ) :
-- imply
  Γ 0 = 1 :=
-- proof
  hΓ.1

/--
[IsMoritaPadicGamma.natCast_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/MoritaGamma.lean)
-/
@[path]
private lemma natCast_eq
  {p n : ℕ} [Fact p.Prime]
  {Γ : C(PadicInt p, PadicInt p)}
-- given
  (hΓ : IsMoritaPadicGamma p Γ)
  (hn : n > 0) :
-- imply
  Γ (n : PadicInt p) = moritaGammaNat p n :=
-- proof
  hΓ.2.1 n hn

/--
[IsMoritaPadicGamma.isUnit](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/MoritaGamma.lean)
-/
@[path]
private lemma isUnit
  {p : ℕ} [Fact p.Prime]
  {Γ : C(PadicInt p, PadicInt p)}
  {x : PadicInt p}
-- given
  (hΓ : IsMoritaPadicGamma p Γ) :
-- imply
  IsUnit (Γ x) :=
-- proof
  hΓ.2.2 x


-- created on 2026-10-20
-- updated on 2026-12-12
