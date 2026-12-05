import Lemma.Nat.Gt_0.of.GtMul
import Lemma.Nat.LtMod.of.Gt_0
import Lemma.Vector.GetRepeat.eq.Get_Mod
open Vector Nat


/--
attribute generated:
- [path](?lemma=Vector.GetRepeat.eq.Get_Mod.of.Lt_Mul)
- [fin](?lemma=Vector.GetRepeat.eq.Get_Mod.of.Lt_Mul)
-/
@[path, fin]
private lemma main
-- given
  (h : k < t * n)
  (v : List.Vector α n) :
-- imply
  have := LtMod.of.Gt_0 (Gt_0.of.GtMul h) k
  (v.repeat t)[k] = v[k % n] := by
-- proof
  have := GetRepeat.eq.Get_Mod v ⟨k, h⟩
  simpa

/-- The function view of `GetRepeat`: the entry at a natural index `k < t * n` of the repeated
function is its entry at `k % n`. -/
@[path, Fun]
private lemma Fun
-- given
  {k : Fin (t * n)}
  (v : Fin n → α) :
-- imply
  Function.repeat v t k = v ⟨(k : ℕ) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simpa using k.isLt))⟩ :=
-- proof
  GetRepeat.eq.Get_Mod.fun v k


-- created on 2025-07-12
-- updated on 2026-11-30
