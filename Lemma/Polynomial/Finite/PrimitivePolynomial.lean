module
public import Initialize.Tactic.Attr.Basic
public import Def.FieldTheory.Finite.PrimitivePolynomial
open scoped Polynomial


public abbrev Polynomial.IsPrimitivePolynomial.monic
  [Field F] [Finite F]
  {f : F[X]}
-- given
  (hf : f.IsPrimitivePolynomial) :
-- imply
  f.Monic :=
-- proof
  hf.1

public abbrev Polynomial.IsPrimitivePolynomial.irreducible
  [Field F] [Finite F]
  {f : F[X]}
-- given
  (hf : f.IsPrimitivePolynomial) :
-- imply
  Irreducible f :=
-- proof
  hf.2.1

public abbrev Polynomial.IsPrimitivePolynomial.root_orderOf
  [Field F] [Finite F]
  {f : F[X]}
-- given
  (hf : f.IsPrimitivePolynomial) :
-- imply
  orderOf (AdjoinRoot.root f) = Nat.card F ^ f.natDegree - 1 :=
-- proof
  hf.2.2

public abbrev Polynomial.IsPrimitivePolynomial.iff
  [Field F] [Finite F]
  {f : F[X]} :
-- imply
  f.IsPrimitivePolynomial ↔ f.Monic ∧ Irreducible f ∧
      orderOf (AdjoinRoot.root f) = Nat.card F ^ f.natDegree - 1 :=
-- proof
  Iff.rfl

public abbrev Polynomial.IsPrimitivePolynomial.iff_isPrimitiveRoot
  [Field F] [Finite F]
  {f : F[X]} :
-- imply
  f.IsPrimitivePolynomial ↔ f.Monic ∧ Irreducible f ∧
      IsPrimitiveRoot (AdjoinRoot.root f)
        (Nat.card F ^ f.natDegree - 1) := by
-- proof
  unfold Polynomial.IsPrimitivePolynomial
  exact and_congr Iff.rfl
    (and_congr Iff.rfl (IsPrimitiveRoot.iff_orderOf).symm)

public abbrev Polynomial.IsPrimitivePolynomial.zmod_iff
  [Field F] [Finite F]
  {p : ℕ} [Fact p.Prime]
  {f : (ZMod p)[X]} :
-- imply
  f.IsPrimitivePolynomial ↔ f.Monic ∧ Irreducible f ∧
      orderOf (AdjoinRoot.root f) = p ^ f.natDegree - 1 := by
-- proof
  unfold Polynomial.IsPrimitivePolynomial
  rw [Nat.card_eq_fintype_card, ZMod.card p]


/--
[IsPrimitivePolynomial.monic](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/FieldTheory/Finite/PrimitivePolynomial.lean)
-/
@[path]
private lemma main
  [Field F] [Finite F]
  {f : F[X]}
-- given
  (h : f.IsPrimitivePolynomial) :
-- imply
  f.Monic :=
-- proof
  Polynomial.IsPrimitivePolynomial.monic h

/--
[IsPrimitivePolynomial.irreducible](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/FieldTheory/Finite/PrimitivePolynomial.lean)
-/
@[path]
private lemma irreducible
  [Field F] [Finite F]
  {f : F[X]}
-- given
  (h : f.IsPrimitivePolynomial) :
-- imply
  Irreducible f :=
-- proof
  Polynomial.IsPrimitivePolynomial.irreducible h

/--
[IsPrimitivePolynomial.root_orderOf](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/FieldTheory/Finite/PrimitivePolynomial.lean)
-/
@[path]
private lemma root_orderOf
  [Field F] [Finite F]
  {f : F[X]}
-- given
  (h : f.IsPrimitivePolynomial) :
-- imply
  orderOf (AdjoinRoot.root f) = Nat.card F ^ f.natDegree - 1 :=
-- proof
  Polynomial.IsPrimitivePolynomial.root_orderOf h

/--
[IsPrimitivePolynomial.iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/FieldTheory/Finite/PrimitivePolynomial.lean)
-/
@[path]
private lemma iff
  [Field F] [Finite F]
  {f : F[X]} :
-- imply
  f.IsPrimitivePolynomial ↔ f.Monic ∧ Irreducible f ∧
      orderOf (AdjoinRoot.root f) = Nat.card F ^ f.natDegree - 1 :=
-- proof
  Polynomial.IsPrimitivePolynomial.iff

/--
[IsPrimitivePolynomial.iff_isPrimitiveRoot](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/FieldTheory/Finite/PrimitivePolynomial.lean)
-/
@[path]
private lemma iff_isPrimitiveRoot
  [Field F] [Finite F]
  {f : F[X]} :
-- imply
  f.IsPrimitivePolynomial ↔ f.Monic ∧ Irreducible f ∧
      IsPrimitiveRoot (AdjoinRoot.root f)
        (Nat.card F ^ f.natDegree - 1) :=
-- proof
  Polynomial.IsPrimitivePolynomial.iff_isPrimitiveRoot

/--
[IsPrimitivePolynomial.zmod_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/FieldTheory/Finite/PrimitivePolynomial.lean)
-/
@[path]
private lemma zmod_iff
  [Field F] [Finite F]
  {p : ℕ} [Fact p.Prime]
  {f : (ZMod p)[X]} :
-- imply
  f.IsPrimitivePolynomial ↔ f.Monic ∧ Irreducible f ∧
      orderOf (AdjoinRoot.root f) = p ^ f.natDegree - 1 :=
-- proof
  Polynomial.IsPrimitivePolynomial.zmod_iff (F := ZMod p)


-- created on 2026-10-20
-- updated on 2026-12-13
