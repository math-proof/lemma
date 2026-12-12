import Lemma.Fin.Eq_Fin.of.EqVal
import Lemma.List.EqTake.of.LeLength
import Lemma.List.Drop.eq.Nil.of.LeLength
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Vector.GetMap.eq.UFnGet
open Fin List Vector


/--
attribute generated:
- [path](?lemma=Vector.SplitAt.as.VectorList.of.LeLength)
- [cast](?lemma=Vector.SplitAt.eq.Cast_VectorList.of.LeLength)
-/
@[path, cast]
private lemma main
  {s : List ℕ}
-- given
  (h : d ≥ s.length)
  (v : List.Vector α s.prod) :
-- imply
  v.splitAt d ≃ v.map (fun x => (⟨[x], by simp [Drop.eq.Nil.of.LeLength h]⟩ : List.Vector α (s.drop d).prod)) := by
-- proof
  apply SEq.of.All_EqGetS.Eq.fin
  ·
    intro t
    have h_t := t.isLt
    ext j
    rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
    simp [Drop.eq.Nil.of.LeLength h]
    have h_j := j.isLt
    simp [Drop.eq.Nil.of.LeLength h] at h_j
    have h_j := Eq_Fin.of.EqVal h_j
    simp [h_j]
    erw [GetMap.eq.UFnGet.fin]
    rfl
  ·
    rw [EqTake.of.LeLength h]

@[path, cast]
private lemma Fun
  {s : List ℕ}
-- given
  (h : d ≥ s.length)
  (v : Fin s.prod → α) :
-- imply
  SEq (Vector := fun k => Fin k → Fin (s.drop d).prod → α) (v.splitAt d) (v.map fun x => Function.replicate (s.drop d).prod x) := by
-- proof
  have h_drop : s.drop d = [] := Drop.eq.Nil.of.LeLength h
  have h_take : s.take d = s := EqTake.of.LeLength h
  have h_prod_drop : (s.drop d).prod = 1 := by rw [h_drop]; rfl
  have h_prod_take : (s.take d).prod = s.prod := by rw [h_take]
  apply SEq.of.All_EqGetS.Eq.fun (h_n := h_prod_take)
  intro i
  funext j
  have h_j0 : (j : ℕ) = 0 := by
    have hj : (j : ℕ) < (s.drop d).prod := j.isLt
    have hprod : (s.drop d).prod = 1 := by rw [h_drop]; rfl
    omega
  change v.splitAt d i j = v[i.cast h_prod_take]
  unfold Function.splitAt
  apply congrArg v
  apply Fin.ext
  simp only [h_j0, h_prod_drop, Nat.zero_add, Nat.one_mul]
  rfl


-- created on 2026-07-22
-- updated on 2026-12-12
