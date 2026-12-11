import Instance.HSub.FunctionFin.Type.FunctionFin
import Lemma.Vector.GetSub.eq.SubGetS
open Vector


@[path]
private lemma main
  [SubNegMonoid α]
-- given
  (x : List.Vector α n)
  (a : α) :
-- imply
  x - a = x - List.Vector.replicate n a := by
-- proof
  conv_lhs => simp [HSub.hSub]
  ext i
  rw [GetSub.eq.SubGetS.fin]
  simp [HSub.hSub]

@[path]
private lemma Fun
  [SubNegMonoid α]
-- given
  (x : Fin n → α)
  (a : α) :
-- imply
  x - a = x - Function.replicate n a :=
-- proof
  rfl


-- created on 2025-12-03
-- updated on 2026-11-30
