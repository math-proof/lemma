module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.NumberTheory.Padics.PontryaginDual
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[PadicPontryaginDual_ext](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/PontryaginDual.lean)
-/
@[path]
private lemma main
  [AddCommGroup A]
  {p : ℕ} [Fact p.Prime] [Module ℤ_[p] A]
  {φ ψ : PadicPontryaginDual p A}
-- given
  (h : ∀ a, φ a = ψ a) :
-- imply
  φ = ψ :=
-- proof
  LinearMap.ext fun a => h a


/--
[PadicPontryaginDual_ext](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/PontryaginDual.lean)
-/
public abbrev MetaMathlibExt.PadicPontryaginDual_ext := @_root_.main


/--
[padicQuotientMap_algebraMap_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/PontryaginDual.lean)
-/
@[path]
private lemma padicQuotientMap_algebraMap_eq_zero_path
  {p : ℕ} [Fact p.Prime]
  {z : ℤ_[p]} :
-- imply
  padicQuotientMap p (algebraMap ℤ_[p] ℚ_[p] z) = 0 := by
-- proof
  unfold padicQuotientMap
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨z, rfl⟩


/--
[padicQuotientMap_algebraMap_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/PontryaginDual.lean)
-/
public abbrev MetaMathlibExt.padicQuotientMap_algebraMap_eq_zero := @_root_.padicQuotientMap_algebraMap_eq_zero_path


/--
[smul_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/PontryaginDual.lean)
-/
@[path]
private lemma smul_apply_path
  [Group G] [AddCommGroup A] [DistribMulAction G A]
  {p : ℕ} [Fact p.Prime] [Module ℤ_[p] A] [SMulCommClass G ℤ_[p] A]
  {g : G}
  {φ : PadicPontryaginDual p A}
  {a : A} :
-- imply
  (g • φ) a = φ (g⁻¹ • a) :=
-- proof
  rfl


/--
[smul_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/PontryaginDual.lean)
-/
public abbrev MetaMathlibExt.smul_apply := @_root_.smul_apply_path


/--
[padicQuotientMap_mkQ_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Padics/PontryaginDual.lean)
-/
@[path]
private lemma padicQuotientMap_mkQ_eq_path
  {p : ℕ} [Fact p.Prime]
  {x : ℚ_[p]} :
-- imply
  padicQuotientMap p x = Submodule.Quotient.mk x :=
-- proof
  rfl


-- created on 2026-10-20
-- updated on 2026-12-30