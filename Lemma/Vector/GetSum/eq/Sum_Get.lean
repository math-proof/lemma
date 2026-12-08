import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Lemma.Finset.UFnSum.eq.Sum_UFn.All_EqUFnAdd.EqUFn_0
import Instance.Data.Vector.Vector
open Vector Finset


/--
attribute generated:
- [path](?lemma=Vector.GetSum.eq.Sum_Get)
- [fin](?lemma=Vector.GetSum.eq.Sum_Get)
-/
@[path, fin]
private lemma main
  [AddCommMonoid α]
  [DecidableEq ι]
-- given
  (s : Finset ι)
  (x : ι → List.Vector α n)
  (k : Fin n) :
-- imply
  (∑ i ∈ s, x i)[k] = ∑ i ∈ s, (x i)[k] := by
-- proof
  let f := fun v : List.Vector α n => v[k]
  have h_f0 : f 0 = 0 := by
    apply EqGet0_0
  have h_add : ∀ a b : List.Vector α n, f (a + b) = f a + f b := by
    intro a b
    simp [f]
    apply GetAdd.eq.AddGetS
  have := UFnSum.eq.Sum_UFn.All_EqUFnAdd.EqUFn_0 h_f0 h_add s x
  simp [f] at this
  assumption

@[path, Fun]
private lemma Fun
  [AddCommMonoid α]
  [DecidableEq ι]
-- given
  (s : Finset ι)
  (x : ι → Fin n → α)
  (k : Fin n) :
-- imply
  (∑ i ∈ s, x i)[k] = ∑ i ∈ s, (x i)[k] := by
-- proof
  simp


-- created on 2025-11-06
-- updated on 2026-11-29
