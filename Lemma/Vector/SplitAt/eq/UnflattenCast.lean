import Def.Data.Vector.Basic.Part2
import Lemma.List.Prod.eq.MulProdS
import Lemma.Vector.GetCast.eq.Get.of.Eq
open List Vector


/--
attribute generated:
- [path](?lemma=Vector.SplitAt.eq.UnflattenCast)
- [comm](?lemma=Vector.UnflattenCast.eq.SplitAt)
-/
@[path, comm]
private lemma main
  {s : List ℕ}
-- given
  (v : List.Vector α s.prod)
  (d : ℕ) :
-- imply
  v.splitAt d = (cast (congrArg (List.Vector α) (Prod.eq.MulProdS s d)) v).unflatten := by
-- proof
  simp [List.Vector.splitAt]

@[path, comm]
private lemma Fun
  {s : List ℕ}
-- given
  (v : Fin s.prod → α)
  (d : ℕ) :
-- imply
  v.splitAt d = (cast (congrArg (fun n => Fin n → α) (Prod.eq.MulProdS s d)) v).unflatten := by
-- proof
  funext i j
  change v.splitAt d i j =
    Function.unflatten (cast (congrArg (fun n => Fin n → α) (Prod.eq.MulProdS s d)) v) i j
  unfold Function.unflatten
  have h_cast : cast (congrArg (fun n => Fin n → α) (Prod.eq.MulProdS s d)) v
      (finProdFinEquiv (i, j)) =
      v[(finProdFinEquiv (i, j)).cast (Prod.eq.MulProdS s d).symm] :=
    GetCast.eq.Get.of.Eq.fun (Prod.eq.MulProdS s d) v (finProdFinEquiv (i, j))
  rw [h_cast]
  unfold Function.splitAt
  apply congrArg v
  apply Fin.ext
  simp [finProdFinEquiv]


-- created on 2025-07-12
-- updated on 2026-12-10
