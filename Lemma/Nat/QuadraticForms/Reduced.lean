module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.QuadraticForms.Reduced
open BinaryQuadraticForm


public abbrev BinaryQuadraticForm.IsGaussReduced_iff
  {a b c : ℤ} :
-- imply
  IsGaussReduced a b c ↔
      a > 0 ∧ 0 > discrim a b c ∧ abs b ≤ a ∧ a ≤ c ∧
        ((abs b = a ∨ a = c) → b ≥ 0) :=
-- proof
  Iff.rfl

/--
[IsGaussReduced_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticForms/Reduced.lean)
-/
@[path]
private lemma main
  {a b c : ℤ} :
-- imply
  IsGaussReduced a b c ↔
      a > 0 ∧ 0 > discrim a b c ∧ abs b ≤ a ∧ a ≤ c ∧
        ((abs b = a ∨ a = c) → b ≥ 0) :=
-- proof
  BinaryQuadraticForm.IsGaussReduced_iff

public abbrev BinaryQuadraticForm.IsGaussReduced.mk
  {a b c : ℤ}
-- given
  (hpos : a > 0)
  (hdisc : 0 > discrim a b c)
  (habs : abs b ≤ a)
  (hac : a ≤ c)
  (hbnd : (abs b = a ∨ a = c) → b ≥ 0) :
-- imply
  IsGaussReduced a b c :=
-- proof
  ⟨hpos, hdisc, habs, hac, hbnd⟩

/--
[IsGaussReduced.mk](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticForms/Reduced.lean)
-/
@[path]
private lemma isGaussReduced_mk_path
  {a b c : ℤ}
-- given
  (hpos : a > 0)
  (hdisc : 0 > discrim a b c)
  (habs : abs b ≤ a)
  (hac : a ≤ c)
  (hbnd : (abs b = a ∨ a = c) → b ≥ 0) :
-- imply
  IsGaussReduced a b c :=
-- proof
  BinaryQuadraticForm.IsGaussReduced.mk hpos hdisc habs hac hbnd

public abbrev BinaryQuadraticForm.IsGaussReduced.pos
  {a b c : ℤ}
-- given
  (h : IsGaussReduced a b c) :
-- imply
  a > 0 :=
-- proof
  h.1

/--
[IsGaussReduced.pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticForms/Reduced.lean)
-/
@[path]
private lemma isGaussReduced_pos_path
  {a b c : ℤ}
-- given
  (h : IsGaussReduced a b c) :
-- imply
  a > 0 :=
-- proof
  BinaryQuadraticForm.IsGaussReduced.pos h

public abbrev BinaryQuadraticForm.IsGaussReduced.discrim_neg
  {a b c : ℤ}
-- given
  (h : IsGaussReduced a b c) :
-- imply
  0 > discrim a b c :=
-- proof
  h.2.1

/--
[IsGaussReduced.discrim_neg](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticForms/Reduced.lean)
-/
@[path]
private lemma isGaussReduced_discrim_neg_path
  {a b c : ℤ}
-- given
  (h : IsGaussReduced a b c) :
-- imply
  0 > discrim a b c :=
-- proof
  BinaryQuadraticForm.IsGaussReduced.discrim_neg h

public abbrev BinaryQuadraticForm.IsGaussReduced.abs_le
  {a b c : ℤ}
-- given
  (h : IsGaussReduced a b c) :
-- imply
  abs b ≤ a :=
-- proof
  h.2.2.1

/--
[IsGaussReduced.abs_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticForms/Reduced.lean)
-/
@[path]
private lemma isGaussReduced_abs_le_path
  {a b c : ℤ}
-- given
  (h : IsGaussReduced a b c) :
-- imply
  abs b ≤ a :=
-- proof
  BinaryQuadraticForm.IsGaussReduced.abs_le h

public abbrev BinaryQuadraticForm.IsGaussReduced.le
  {a b c : ℤ}
-- given
  (h : IsGaussReduced a b c) :
-- imply
  a ≤ c :=
-- proof
  h.2.2.2.1

/--
[IsGaussReduced.le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticForms/Reduced.lean)
-/
@[path]
private lemma isGaussReduced_le_path
  {a b c : ℤ}
-- given
  (h : IsGaussReduced a b c) :
-- imply
  a ≤ c :=
-- proof
  BinaryQuadraticForm.IsGaussReduced.le h

public abbrev BinaryQuadraticForm.IsGaussReduced.boundary
  {a b c : ℤ}
-- given
  (h : IsGaussReduced a b c) :
-- imply
  (abs b = a ∨ a = c) → b ≥ 0 :=
-- proof
  h.2.2.2.2

/--
[IsGaussReduced.boundary](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticForms/Reduced.lean)
-/
@[path]
private lemma isGaussReduced_boundary_path
  {a b c : ℤ}
-- given
  (h : IsGaussReduced a b c) :
-- imply
  (abs b = a ∨ a = c) → b ≥ 0 :=
-- proof
  BinaryQuadraticForm.IsGaussReduced.boundary h

public abbrev BinaryQuadraticForm.IsGaussReduced.neg_le
  {a b c : ℤ}
-- given
  (h : IsGaussReduced a b c) :
-- imply
  -a ≤ b :=
-- proof
  (_root_.abs_le.mp h.abs_le).1

/--
[IsGaussReduced.neg_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticForms/Reduced.lean)
-/
@[path]
private lemma isGaussReduced_neg_le_path
  {a b c : ℤ}
-- given
  (h : IsGaussReduced a b c) :
-- imply
  -a ≤ b :=
-- proof
  BinaryQuadraticForm.IsGaussReduced.neg_le h

public abbrev BinaryQuadraticForm.IsGaussReduced.le_of_abs_le
  {a b c : ℤ}
-- given
  (h : IsGaussReduced a b c) :
-- imply
  b ≤ a :=
-- proof
  (_root_.abs_le.mp h.abs_le).2

/--
[IsGaussReduced.le_of_abs_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticForms/Reduced.lean)
-/
@[path]
private lemma isGaussReduced_le_of_abs_le_path
  {a b c : ℤ}
-- given
  (h : IsGaussReduced a b c) :
-- imply
  b ≤ a :=
-- proof
  BinaryQuadraticForm.IsGaussReduced.le_of_abs_le h

public abbrev BinaryQuadraticForm.IsGaussReduced.loose_bounds
  {a b c : ℤ}
-- given
  (h : IsGaussReduced a b c) :
-- imply
  -a ≤ b ∧ b ≤ a :=
-- proof
  _root_.abs_le.mp h.abs_le

/--
[IsGaussReduced.loose_bounds](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticForms/Reduced.lean)
-/
@[path]
private lemma isGaussReduced_loose_bounds_path
  {a b c : ℤ}
-- given
  (h : IsGaussReduced a b c) :
-- imply
  -a ≤ b ∧ b ≤ a :=
-- proof
  BinaryQuadraticForm.IsGaussReduced.loose_bounds h


-- created on 2026-10-20
-- updated on 2026-12-14
