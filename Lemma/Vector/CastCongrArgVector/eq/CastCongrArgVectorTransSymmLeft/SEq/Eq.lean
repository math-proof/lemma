import Lemma.Bool.SEq.is.Eq
import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
open Bool Vector


@[path]
private lemma left
  {V : α → Sort v}
  {a : V n_a}
  {b : V n_b}
-- given
  (h_a : n_a = n_a')
  (h : a ≃ b) :
-- imply
  cast (congrArg V h_a) a = cast (congrArg V (h.left.symm.trans h_a)) b := by
-- proof
  apply Eq.of.SEq
  apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq h_a (h.left.symm.trans h_a) h

@[path]
private lemma main
  {V : α → Sort v}
  {a : V n_a}
  {b : V n_b}
-- given
  (h_b : n_b = n_b')
  (h : a ≃ b) :
-- imply
  cast (congrArg V (h.left.trans h_b)) a = cast (congrArg V h_b) b := by
-- proof
  apply Eq.of.SEq
  apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (h.left.trans h_b) h_b h


-- created on 2026-07-30
-- updated on 2026-12-14
