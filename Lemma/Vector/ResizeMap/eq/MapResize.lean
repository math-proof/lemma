import Lemma.Vector.Eq.is.All_EqGetS
import Lemma.Vector.GetResize.eq.Ite_Get_Mod
open Nat Vector


/--
attribute generated:
- [path](?lemma=Vector.ResizeMap.eq.MapResize)
- [comm](?lemma=Vector.MapResize.eq.ResizeMap)
-/
@[path, comm]
private lemma main
  [Zero α] [Zero β]
  {f : α → β}
-- given
  (h0 : f 0 = 0)
  (v : List.Vector α n)
  (m : ℕ) :
-- imply
  (v.map f).resize m = (v.resize m).map f := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro i
  have hL : ((v.map f).resize m)[i] = if h : ↑i < m / n * n then (v.map f)[↑i % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h))) else 0 :=
    GetResize.eq.Ite_Get_Mod.fin (v.map f) m i
  have hR : (v.resize m)[i] = if h : ↑i < m / n * n then v[↑i % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h))) else 0 :=
    GetResize.eq.Ite_Get_Mod.fin v m i
  change ((v.map f).resize m)[i] = ((v.resize m).map f)[i]
  rw [hL]
  have hmap : ((v.resize m).map f)[i] = f (v.resize m)[i] := by
    change List.Vector.get _ i = _
    rw [List.Vector.get_map]
    rfl
  rw [hmap, hR]
  split_ifs <;> aesop

@[path, comm]
private lemma Fun
  [Zero α] [Zero β]
  {f : α → β}
-- given
  (h0 : f 0 = 0)
  (v : Fin n → α)
  (m : ℕ) :
-- imply
  (v.map f).resize m = (v.resize m).map f := by
-- proof
  funext i
  have hL := GetResize.eq.Ite_Get_Mod.fun (v.map f) i
  have hR := GetResize.eq.Ite_Get_Mod.fun v i
  change ((v.map f).resize m)[i] = f (v.resize m)[i]
  rw [hL, hR]
  split_ifs with h
  · rfl
  · exact h0.symm


-- created on 2026-08-12
-- updated on 2026-12-09
