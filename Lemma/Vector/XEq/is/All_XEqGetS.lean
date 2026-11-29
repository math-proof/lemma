import Instance.Data.Vector.Functions


/--
attribute generated:
- [path](?lemma=Vector.XEq.is.All_XEqGetS)
- [comm](?lemma=Vector.XEq.is.All_XEqGetS)
- [mp](?lemma=Vector.XEq.is.All_XEqGetS)
- [mpr](?lemma=Vector.XEq.is.All_XEqGetS)
- [fin](?lemma=Vector.XEq.is.All_XEqGetS)
- [fin.comm](?lemma=Vector.XEq.is.All_XEqGetS)
- [fin.mp](?lemma=Vector.XEq.is.All_XEqGetS)
- [fin.mpr](?lemma=Vector.XEq.is.All_XEqGetS)
-/
@[path, comm, mp, mpr, fin, fin.comm, fin.mp, fin.mpr]
private lemma main
  [XEq α]
-- given
  (a b : List.Vector α n) :
-- imply
  a ≈ b ↔ ∀ i : Fin n, a[i] ≈ b[i] := by
-- proof
  aesop


-- created on 2025-12-23
