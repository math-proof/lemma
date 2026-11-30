import Def.Data.Vector.Basic.Part2
import Instance.Data.Vector.Vector
import Lemma.Bool.HEq.of.All_Eq.Eq.Eq
import Lemma.List.Prod.eq.Foldr
import Lemma.Bool.HEq.of.All_HEq.Eq
import Lemma.Bool.Imp_Decidable.of.Eq
open List Bool


/--
attribute generated:
- [path](?lemma=Vector.GetSplitAt_1.eq.GetUnflatten)
- [comm](?lemma=Vector.GetSplitAt_1.eq.GetUnflatten)
- [fin](?lemma=Vector.GetSplitAt_1.eq.GetUnflatten)
- [fin.comm](?lemma=Vector.GetSplitAt_1.eq.GetUnflatten)
-/
@[path, comm, fin, fin.comm]
private lemma main
-- given
  (v : List.Vector α (n :: s).prod)
  (i : Fin n) :
-- imply
  (v.splitAt 1)[i] = v.unflatten[i] := by
-- proof
  unfold List.Vector.splitAt
  simp [GetElem.getElem]
  congr
  ·
    simp
  ·
    simp
  .
    grind
  repeat simp

@[path, comm, Fun, Fun.comm]
private lemma Fun
-- given
  (v : Fin (n :: s).prod → α)
  (i : Fin n) :
-- imply
  (v.splitAt 1) ⟨i, by
    simp [List.take_succ_cons, List.take_zero, List.prod_cons, List.prod_nil]⟩ = v.unflatten[i] := by
-- proof
  funext j
  unfold Function.splitAt Function.unflatten finProdFinEquiv
  dsimp
  apply congrArg v
  apply Fin.ext
  simp [List.drop_succ_cons, List.drop_zero, List.prod]


-- created on 2025-07-16
-- updated on 2026-11-30
