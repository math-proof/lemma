import Def.Data.Vector.Basic


@[path]
private lemma main {m : ℕ} {s t : Slice}
-- given
  (h : s = t) (x : Fin m → α) (j : Fin (s.length m)) :
-- imply
  x.getSliceFin s j = x.getSliceFin t ⟨j.val, by simpa only [← h] using j.isLt⟩ := by
-- proof
  subst h
  rfl


-- created on 2026-12-20
