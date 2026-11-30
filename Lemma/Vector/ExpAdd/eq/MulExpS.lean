import Lemma.Real.ExpAdd.eq.MulExpS
import Lemma.Vector.GetAdd.eq.AddGet
import Lemma.Vector.GetAdd.eq.AddGetS
import Lemma.Vector.GetExp.eq.ExpGet
import Lemma.Vector.GetMul.eq.MulGet
import Lemma.Vector.GetMul.eq.MulGetS
open Real Vector Exp


@[path]
private lemma main
  [Exp α]
-- given
  (a b : List.Vector α n) :
-- imply
  exp (a + b) = exp a * exp b := by
-- proof
  ext i
  rw [GetExp.eq.ExpGet.fin]
  rw [GetAdd.eq.AddGetS.fin]
  rw [GetMul.eq.MulGetS.fin]
  simp [GetExp.eq.ExpGet.fin]
  rw [ExpAdd.eq.MulExpS]

@[path]
private lemma Fun
  [Exp α]
-- given
  (a b : Fin n → α) :
-- imply
  exp (a + b) = exp a * exp b := by
-- proof
  ext i
  exact ExpAdd.eq.MulExpS

@[path]
private lemma scalar
  [Exp α]
-- given
  (x : List.Vector α n)
  (a : α) :
-- imply
  exp (x + a) = exp x * exp a := by
-- proof
  ext i
  rw [GetExp.eq.ExpGet.fin]
  rw [GetAdd.eq.AddGet.fin]
  rw [GetMul.eq.MulGet.fin]
  simp [GetExp.eq.ExpGet.fin]
  rw [@Real.ExpAdd.eq.MulExpS]

@[path]
private lemma Fun_scalar
  [Exp α]
-- given
  (x : Fin n → α)
  (a : α) :
-- imply
  exp (x + a) = exp x * exp a := by
-- proof
  ext i
  exact ExpAdd.eq.MulExpS


-- created on 2025-11-30
-- updated on 2026-11-29
