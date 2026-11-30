import Def.Data.Vector.Basic.Part2
import Lemma.Vector.EqReplicate0_0
import Lemma.Vector.Flatten0.eq.Zero
open Vector


@[path]
private lemma main
  [Zero α]
-- given
  (v : List.Vector α n) :
-- imply
  v.repeat 0 = (0 : List.Vector α (0 * n)) := by
-- proof
  unfold List.Vector.repeat
  rw [Vector.EqReplicate0_0 v, Flatten0.eq.Zero 0 n]

/-- The function view of `EqRepeat_0'0`: repeating a function zero times is zero. -/
@[path, comm]
private lemma Fun
  [Zero α]
-- given
  (v : Fin n → α) :
-- imply
  Function.repeat v 0 = 0 := by
-- proof
  funext i
  exact absurd i.isLt (by omega)


-- created on 2026-07-12
-- updated on 2026-11-30
