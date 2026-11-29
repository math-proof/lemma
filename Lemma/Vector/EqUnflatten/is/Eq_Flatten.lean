import Lemma.Vector.EqUnflattenFlatten
open Vector


/--
attribute generated:
- [path](?lemma=Vector.EqUnflatten.is.Eq_Flatten)
- [comm](?lemma=Vector.EqUnflatten.is.Eq_Flatten)
- [mp](?lemma=Vector.EqUnflatten.is.Eq_Flatten)
- [mpr](?lemma=Vector.EqUnflatten.is.Eq_Flatten)
- [mp.comm](?lemma=Vector.EqUnflatten.is.Eq_Flatten)
- [mpr.comm](?lemma=Vector.EqUnflatten.is.Eq_Flatten)
- [comm.is](?lemma=Vector.EqUnflatten.is.Eq_Flatten)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private lemma main
-- given
  (v : List.Vector α (m * n))
  (u : List.Vector (List.Vector α n) m) :
-- imply
  v.unflatten = u ↔ v = u.flatten := by
-- proof
  constructor <;>
    intro h
  ·
    rw [← h]
    rw [EqFlattenUnflatten]
  ·
    rw [h]
    rw [EqUnflattenFlatten]


-- created on 2025-11-14
