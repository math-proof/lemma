import Lemma.Set.EqUnionInter__SDiff
import Lemma.Set.IffInS.of.Eq
import Lemma.Set.In_Union.is.OrInS
open Set


/--
attribute generated:
- [path](?lemma=Set.In.is.In_Inter.ou.In_SDiff)
- [comm](?lemma=Set.In.is.In_Inter.ou.In_SDiff)
- [mp](?lemma=Set.In.is.In_Inter.ou.In_SDiff)
- [mpr](?lemma=Set.In.is.In_Inter.ou.In_SDiff)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (A B : Set α)
  (x : α) :
-- imply
  x ∈ A ↔ x ∈ A ∩ B ∨ x ∈ A \ B := by
-- proof
  have := EqUnionInter__SDiff (s := A) (t := B)
  have := IffInS.of.Eq this x
  rw [In_Union.is.OrInS] at this
  rwa [Iff.comm]


-- created on 2018-02-21
-- updated on 2025-05-01
