import Lemma.Nat.Ge.Ge.Ge
import Lemma.Set.In_Iic.is.Le
open Set Nat


@[path]
private lemma main
  [Preorder α]
  {x y z : α}
-- given
  (hz : z ∈ Iic y)
  (hxy : x ≥ y) :
-- imply
  x ≥ z := by
-- proof
  apply Ge.Ge.Ge hxy
  exact ge_iff_le.mpr (Le.of.In_Iic hz)


-- created on 2018-07-01
