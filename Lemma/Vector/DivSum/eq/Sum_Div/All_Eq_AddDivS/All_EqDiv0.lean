import Lemma.Finset.UFnSum.eq.Sum_UFn.All_EqUFnAdd.EqUFn_0
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open Finset


/--
attribute generated:
- [path](?lemma=Vector.DivSum.eq.Sum_Div.All_Eq_AddDivS.All_EqDiv0)
- [comm](?lemma=Vector.Sum_Div.eq.DivSum.All_Eq_AddDivS.All_EqDiv0)
-/
@[path, comm]
private lemma main
  [AddCommMonoid N]
  [Div N]
-- given
  (h₀ : ∀ x : N, 0 / x = 0)
  (h₁ : ∀ a b x : N, (a + b) / x = a / x + b / x)
  (a : Fin n → N)
  (x : N) :
-- imply
  (∑ i : Fin n, a[i]) / x = ∑ i : Fin n, a[i] / x := by
-- proof
  apply UFnSum.eq.Sum_UFn.All_EqUFnAdd.EqUFn_0 (f := fun t => t / x)
  ·
    exact h₀ x
  ·
    intro a b
    exact h₁ a b x


-- created on 2026-08-15
-- updated on 2026-12-19
