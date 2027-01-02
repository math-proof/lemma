module
public import Mathlib
public import Abbrev.DedekindCut.SetReal
open Chapter5


public lemma Chapter5.DedekindCut.toSet_R_nonempty
-- given
  (c : DedekindCut) :
-- imply
  c.toSet_R.Nonempty := by
-- proof
  exact c.nonempty.image _


-- created on 2027-01-02
