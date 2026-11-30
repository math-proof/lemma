import Lemma.Vector.GetRepeat.eq.Get_Mod
open Vector


@[path]
private lemma main
-- given
  (m n : ℕ)
  (x : α) :
-- imply
  (List.Vector.replicate n x).repeat m = List.Vector.replicate (m * n) x := by
-- proof
  ext i
  simp [GetRepeat.eq.Get_Mod.fin]

/-- The function view of `RepeatReplicate`: repeating a constant function is constant. -/
@[path]
private lemma Fun
-- given
  (m n : ℕ)
  (x : α) :
-- imply
  Function.repeat (Function.replicate n x) m = Function.replicate (m * n) x := by
-- proof
  funext i
  simp [Function.repeat, Function.replicate, Function.flatten]


-- created on 2025-11-30
-- updated on 2026-11-30
