import Lemma.Vector.GetSplitAt_1.eq.GetUnflatten
import Lemma.Vector.GetCast.eq.Get.of.Eq
open List Vector


/--
attribute generated:
- [path](?lemma=Vector.GetSplitAt_1.eq.GetUnflattenCast)
- [comm](?lemma=Vector.GetUnflattenCast.eq.GetSplitAt_1)
- [fin](?lemma=Vector.GetSplitAt_1.eq.GetUnflattenCast.fin)
- [fin.comm](?lemma=Vector.GetUnflattenCast.eq.GetSplitAt_1.fin)
-/
@[path, comm, fin, fin.comm]
private lemma main
  {s : List ℕ}
-- given
  (v : List.Vector α s.prod)
  (i : Fin (s.take 1).prod) :
-- imply
  (v.splitAt 1)[i] = (cast (congrArg (List.Vector α) (Prod.eq.MulProdS s 1)) v).unflatten[i] := by
-- proof
  match s with
  | [] =>
    simp [List.Vector.splitAt]
  | s₀ :: s =>
    simp [GetElem.getElem]
    erw [GetSplitAt_1.eq.GetUnflatten.fin v ⟨i, by simpa using i.isLt⟩]

@[path, comm, Fun, Fun.comm]
private lemma Fun
  {s : List ℕ}
-- given
  (v : Fin s.prod → α)
  (i : Fin (s.take 1).prod) :
-- imply
  (v.splitAt 1)[i] =
    (cast (congrArg (fun n => Fin n → α) (Prod.eq.MulProdS s 1)) v).unflatten[i] := by
-- proof
  funext j
  change v.splitAt 1 i j =
    Function.unflatten (cast (congrArg (fun n => Fin n → α) (Prod.eq.MulProdS s 1)) v) i j
  unfold Function.unflatten
  have h_cast : cast (congrArg (fun n => Fin n → α) (Prod.eq.MulProdS s 1)) v
      (finProdFinEquiv (i, j)) =
      v[(finProdFinEquiv (i, j)).cast (Prod.eq.MulProdS s 1).symm] :=
    GetCast.eq.Get.of.Eq.fun (Prod.eq.MulProdS s 1) v (finProdFinEquiv (i, j))
  rw [h_cast]
  unfold Function.splitAt
  apply congrArg v
  apply Fin.ext
  simp [finProdFinEquiv]


-- created on 2025-10-08
-- updated on 2026-12-07
