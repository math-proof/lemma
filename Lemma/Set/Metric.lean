module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Data.Sym.Sym2
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Sym.Card
public import Theorem.Geometry.Metric
public import Def.Nat.Nat.Any_Eq.Type
public import Def.Finset.Nat.Type
open scoped Finset
public section


/--
[unitDistNum_le_choose_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Metric.lean)
-/
@[path]
private lemma main
  [MetricSpace X]
  {s : Finset X} :
-- imply
  unitDistNum s ≤ (#s).choose 2 := by
-- proof
  unfold unitDistNum distanceMultiplicity
  calc
    _ ≤ #s.offDiag / 2 := Nat.div_le_div_right (Finset.card_filter_le _ _)
    _ = (#s).choose 2 := by
      rw [Finset.offDiag_card, Nat.choose_two_right, Nat.mul_sub_left_distrib, mul_one]

/--
[unitDistNum_eq_distanceMultiplicity](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Metric.lean)
-/
@[path]
private lemma eq_distanceMultiplicity
  [MetricSpace X]
  {s : Finset X} :
-- imply
  unitDistNum s = distanceMultiplicity s 1 := by
-- proof
  apply unitDistNum_eq_distanceMultiplicity s


lemma unitDistNum_le_choose_two
  [MetricSpace X]
  {s : Finset X} :
-- imply
  unitDistNum s ≤ (#s).choose 2 :=
-- proof
  main

lemma unitDistNum_eq_distanceMultiplicity_eq
  [MetricSpace X]
  {s : Finset X} :
-- imply
  unitDistNum s = distanceMultiplicity s 1 :=
-- proof
  eq_distanceMultiplicity


-- created on 2026-10-20
-- updated on 2026-10-26
