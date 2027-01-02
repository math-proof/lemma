module
public import Lemma.Real.NonemptyToSetRat
public import Lemma.Real.BddAboveToSetRat
public import Lemma.Real.IsLowerSetToSetRat
public import Lemma.Real.All_Any_Gt
public import Structure.Analysis.Section_5_epilogue
@[expose] public section


abbrev Real.toCut (x:ℝ) : Chapter5.DedekindCut :=
 {
   E := x.toSet_Rat
   nonempty := x.toSet_Rat_nonempty
   bounded := x.toSet_Rat_bounded
   lower := x.toSet_Rat_lower
   nomax := x.toSet_Rat_nomax
 }
