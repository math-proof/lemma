import Lemma.Vector.Repeat0.eq.Zero
import Lemma.Vector.EqAppend0S0
import Lemma.Vector.EqCast_0'0.of.Eq
import Lemma.Vector.GetResize.eq.Ite_Get_Mod
open Vector


@[path]
private lemma main
  [Zero α]
-- given
  (n n' : ℕ) :
-- imply
  (0 : List.Vector α n).resize n' = 0 := by
-- proof
  simp only [List.Vector.resize, Repeat0.eq.Zero]
  change cast _ ((0 : List.Vector α (n' / n * n)) ++ (0 : List.Vector α (n' % n))) = 0
  rw [EqAppend0S0, EqCast_0'0.of.Eq (Nat.EqAddMulDiv n' n)]

@[path]
private lemma Fun
  [Zero α]
-- given
  (n n' : ℕ) :
-- imply
  (0 : Fin n → α).resize n' = 0 := by
-- proof
  funext i
  change ((0 : Fin n → α).resize n')[i] = (0 : Fin n' → α)[i]
  rw [GetResize.eq.Ite_Get_Mod.fun (0 : Fin n → α) i]
  split_ifs
  · exact EqGet0_0.fun.fun ⟨i.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at ‹_›))⟩
  · rfl


-- created on 2026-09-16
-- updated on 2026-12-09
