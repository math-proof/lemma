import Lemma.Vector.GetDiv.eq.DivGet
import Lemma.Vector.GetMul.eq.MulGet
import Instance.Data.Vector.Vector
open Vector


/--
attribute generated:
- [path](?lemma=Vector.Div.eq.Mul_Inv)
- [comm](?lemma=Vector.Div.eq.Mul_Inv)
-/
@[path, comm]
private lemma main
  [DivInvMonoid α]
-- given
  (X : List.Vector (List.Vector α n) m)
  (A : List.Vector α n) :
-- imply
  X / A = X * A⁻¹ := by
-- proof
  apply List.Vector.ext
  intro i
  rw [GetDiv.eq.DivGet.fin]
  rw [GetMul.eq.MulGet.fin]
  apply div_eq_mul_inv

@[path, comm]
private lemma Fun
  [DivInvMonoid α]
-- given
  (X : Fin m → Fin n → α)
  (A : Fin n → α) :
-- imply
  X / A = X * A⁻¹ := by
-- proof
  ext i j
  exact div_eq_mul_inv X[i][j] A[j]


-- created on 2025-09-24
-- updated on 2026-11-29
