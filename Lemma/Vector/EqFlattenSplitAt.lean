import Lemma.Vector.EqFlattenUnflatten
import Lemma.Bool.SEqCast.of.Eq
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Instance.HEqual.FunctionFin.FunctionFin
open List Vector Bool Nat


@[path]
private lemma main
  {s : List ℕ}
-- given
  (v : List.Vector α s.prod)
  (d : ℕ) :
-- imply
  (v.splitAt d).flatten ≃ v := by
-- proof
  unfold List.Vector.splitAt
  simp [EqFlattenUnflatten]
  apply SEqCast.of.Eq
  apply Prod.eq.MulProdS

@[path]
private lemma Fun
  {s : List ℕ}
-- given
  (v : Fin s.prod → α)
  (d : ℕ) :
-- imply
  Function.flatten (v.splitAt d) ＝ v := by
-- proof
  have h_eq : s.prod = (s.take d).prod * (s.drop d).prod := Prod.eq.MulProdS s d
  have h_flat : Function.flatten (v.splitAt d) =
      cast (congrArg (fun k => Fin k → α) h_eq) v := by
    funext i
    rw [GetCast.eq.Get.of.Eq.fun.fun h_eq v i]
    unfold Function.flatten Function.splitAt
    apply congrArg v
    apply Fin.ext
    simp [finProdFinEquiv]
    have := EqAddMulDiv i.val (s.drop d).prod
    ring_nf at this ⊢
    omega
  rw [h_flat]
  exact SEqCast.of.Eq (Vector := fun k => Fin k → α) h_eq v


-- created on 2025-07-08
-- updated on 2026-12-09
