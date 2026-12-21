module
public import Lemma.Vector.Eq_Sub.RothBox
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open MathlibExt.NumberTheory.RothAuxiliary Fin Vector


@[path]
private lemma main
  {m : ℕ}
  {r : Fin m → ℕ}
-- given
  (h_r : ∀ h : Fin m, r[h] > 0)
  (h : Fin m)
  (j : RothBox r) :
-- imply
  rothCentered r (rothFlip r h j) h = -rothCentered r j h := by
-- proof
  unfold rothCentered
  rw [Eq_Sub.RothBox]
  change ((r[h] - ↑(j h) : ℕ) : ℝ) / (r[h] : ℝ) - 1 / 2 =
    -(((j h : ℕ) : ℝ) / (r[h] : ℝ) - 1 / 2)
  have hjle : (j h : ℕ) ≤ r[h] := Nat.le_of_lt_succ (j h).isLt
  rw [Nat.cast_sub hjle]
  have hrR : (0 : ℝ) < r[h] := by exact_mod_cast h_r h
  field_simp
  ring


-- created on 2026-10-21
-- updated on 2026-11-29
