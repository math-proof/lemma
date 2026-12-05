import Lemma.Vector.EqGet0_0
open Vector


@[path]
private lemma main
  [Zero α]
-- given
  (n m : ℕ) :
-- imply
  (0 : List.Vector (List.Vector α n) m).transpose = 0 := by
-- proof
  ext j i
  simp [List.Vector.transpose, EqGet0_0.val, EqGet0_0.fin]

@[path]
private lemma Fun
  [Zero α]
-- given
  (n m : ℕ) :
-- imply
  Matrix.transpose (0 : Fin m → Fin n → α) = 0 := by
-- proof
  ext j i
  rfl


-- created on 2026-09-16
-- updated on 2026-12-05
