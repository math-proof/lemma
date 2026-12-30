module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.RingTheory.RelativePDerivation
open MetaMathlibExt
open RelativePDerivation
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[ext](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/RelativePDerivation.lean)
-/
@[path]
private lemma main
  [CommRing A] [CommRing B]
  {p : ℕ} [Fact p.Prime]
  {u : A →+* B}
  {d₁ d₂ : RelativePDerivation p u}
-- given
  (h : ∀ x, (d₁ : A → B) x = (d₂ : A → B) x) :
-- imply
  d₁ = d₂ := by
-- proof
  cases d₁ with
  | mk f₁ h1₁ h2₁ h3₁ =>
    cases d₂ with
    | mk f₂ h1₂ h2₂ h3₂ =>
      simp only [mk.injEq]
      funext x
      exact h x


/--
[ext](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/RelativePDerivation.lean)
-/
public abbrev MetaMathlibExt.RelativePDerivation.ext := @_root_.main



/--
[coe_mk](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/RelativePDerivation.lean)
-/
@[path]
private lemma coe_mk_path
  [CommRing A] [CommRing B]
  {p : ℕ} [Fact p.Prime]
  {u : A →+* B}
  {d : RelativePDerivation p u}
  {x : A} :
-- imply
  (d : A → B) x = d.toFun x :=
-- proof
  rfl


/--
[coe_mk](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/RelativePDerivation.lean)
-/
public abbrev MetaMathlibExt.RelativePDerivation.coe_mk := @_root_.coe_mk_path



/--
[map_one_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/RelativePDerivation.lean)
-/
@[path]
private lemma map_one_eq_zero_path
  [CommRing A] [CommRing B]
  {p : ℕ} [Fact p.Prime]
  {u : A →+* B}
  {d : RelativePDerivation p u} :
-- imply
  (d : A → B) 1 = 0 :=
-- proof
  d.map_one


/--
[map_one_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/RelativePDerivation.lean)
-/
public abbrev MetaMathlibExt.RelativePDerivation.map_one_eq_zero := @_root_.map_one_eq_zero_path



/--
[map_add_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/RelativePDerivation.lean)
-/
@[path]
private lemma map_add_eq_path
  [CommRing A] [CommRing B]
  {p : ℕ} [Fact p.Prime]
  {u : A →+* B}
  {d : RelativePDerivation p u}
  {x y : A} :
-- imply
  (d : A → B) (x + y) =
      (d : A → B) x + (d : A → B) y + pDerivationCorrection p (u x) (u y) :=
-- proof
  d.map_add x y


/--
[map_add_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/RelativePDerivation.lean)
-/
public abbrev MetaMathlibExt.RelativePDerivation.map_add_eq := @_root_.map_add_eq_path



/--
[map_mul_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/RelativePDerivation.lean)
-/
@[path]
private lemma map_mul_eq_path
  [CommRing A] [CommRing B]
  {p : ℕ} [Fact p.Prime]
  {u : A →+* B}
  {d : RelativePDerivation p u}
  {x y : A} :
-- imply
  (d : A → B) (x * y) =
      (u x) ^ p * (d : A → B) y + (u y) ^ p * (d : A → B) x +
        (p : B) * (d : A → B) x * (d : A → B) y :=
-- proof
  d.map_mul x y


-- created on 2026-10-20
-- updated on 2026-12-30