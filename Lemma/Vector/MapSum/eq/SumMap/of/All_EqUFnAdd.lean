import Instance.Data.Fin.Fun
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
  f v.sumFin = (v.map f).sumFin := by
-- proof
  revert v
  induction n with
  | zero =>
    intro v
    have h := hf 0 0
    have h₀ : f 0 = 0 := by grind
    simp [Function.sumFin, List.ofFn_zero, List.sum_nil, h₀]
  | succ n ih =>
    intro v
    have htail := ih (fun k => v[k.succ])
    simp only [Function.sumFin, getElem_fin_fin_apply, List.ofFn_succ, List.sum_cons] at htail ⊢
    rw [hf]
    congr 1


-- created on 2026-07-29
-- updated on 2026-11-30
