import Def.Function.Type
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Lemma.Vector.Sum.eq.Zero
import Lemma.Vector.SumCons.eq.Add_Sum
open Vector


/--
attribute generated:
- [path](?lemma=Vector.MapSum.eq.SumMap.of.All_EqUFnAdd)
- [comm](?lemma=Vector.MapSum.eq.SumMap.of.All_EqUFnAdd)
-/
@[path, comm]
private lemma main
  [AddCommMonoid α]
  [AddCancelCommMonoid β]
  {f : α → β}
-- given
  (hf : ∀ a b, f (a + b) = f a + f b)
  (v : List.Vector α n) :
-- imply
  f v.sum = (v.map f).sum := by
-- proof
  induction v using List.Vector.inductionOn with
  | nil =>
    have h := hf 0 0
    have h₀ : f 0 = 0 := by grind
    simp [Sum.eq.Zero, h₀]
  | cons ih =>
    conv_rhs => rw [List.Vector.map_cons, SumCons.eq.Add_Sum]
    rw [SumCons.eq.Add_Sum, hf, ih]

@[path, comm]
private lemma Fun
  [AddCommMonoid α]
  [AddCancelCommMonoid β]
  {f : α → β}
-- given
  (hf : ∀ x y, f (x + y) = f x + f y)
  (v : Fin n → α) :
-- imply
  f v.sum = (v.map f).sum := by
-- proof
  have h := hf 0 0
  have h₀ : f 0 = 0 := by grind
  have key : ∀ (m : ℕ) (g : Fin m → α), f (∑ i : Fin m, g[i]) = ∑ i : Fin m, f g[i] := by
    intro m
    induction m with
    | zero =>
      intro g
      simp [h₀]
    | succ m ih =>
      intro g
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, hf]
      simpa using ih (fun k => g[k.succ])
  rw [Function.sum, Function.sum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp only [Function.map]
  exact key n v


-- created on 2026-07-29
-- updated on 2026-11-30
