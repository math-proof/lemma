import Lemma.Rat.EqDiv_Div.of.Ne_0
open Rat


/--
attribute generated:
- [path](?lemma=Rat.EqDiv.is.Eq_Div.of.Ne_0)
- [comm](?lemma=Rat.EqDiv.is.Eq_Div.of.Ne_0)
- [mp](?lemma=Rat.EqDiv.is.Eq_Div.of.Ne_0)
- [mpr](?lemma=Rat.EqDiv.is.Eq_Div.of.Ne_0)
-/
@[path, comm, mp, mpr]
private lemma main
  [CommGroupWithZero α]
  {x y k : α}
-- given
  (h_y : y ≠ 0) :
-- imply
  y / x = k ↔ x = y / k := by
-- proof
  constructor <;>
    intro h
  .
    rw [← h]
    rw [EqDiv_Div.of.Ne_0 h_y]
  .
    rw [h]
    rw [EqDiv_Div.of.Ne_0 h_y]


-- created on 2025-12-20
