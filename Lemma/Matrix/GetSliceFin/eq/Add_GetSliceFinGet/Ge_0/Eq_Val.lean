import Lemma.Matrix.Eq_Add_Ite_Get
import Lemma.Vector.GetGet_Slice.eq.Get_Add
import Instance.GetElem.Matrix.Type.Function.Fun_True
open Matrix Vector


@[path]
private lemma main
  [AddCommSemigroup α] [MulZeroOneClass α]
  {n : ℕ}
  {a b : ℤ}
  {i : Fin n}
-- given
  (A : α ^ (n × n))
  (H : Fin n → α)
  (j : Fin (Slice.length ⟨a, b, 1⟩ n))
  (h_a : a = i.val)
  (h_b : b ≥ 0) :
-- imply
  ((A + H • 1) i).getSliceFin ⟨a, b, 1⟩ j =
    (if j.val = 0 then H[i] else 0) + A[i].getSliceFin ⟨a, b, 1⟩ j := by
-- proof
  subst h_a
  lift b to ℕ using h_b
  rw [GetGet_Slice.eq.Get_Add.fun, GetGet_Slice.eq.Get_Add.fun,
    Eq_Add_Ite_Get, _root_.add_comm]
  simp [GetElem.getElem]


-- created on 2026-12-21
