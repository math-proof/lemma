module
public import Initialize.Tactic.Attr.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.TypeStar
public import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
public import Theorem.Data.Vector.Basic
public import Instance.Data.Vector.Basic.Arithmetic


@[path]
lemma main
  [Add α]
-- given
  (a c : List.Vector α n)
  (b d : List.Vector α m) :
-- imply
  a ++ b + (c ++ d) = a + c ++ (b + d) := by
-- proof
  apply Subtype.ext
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain ⟨c, hc⟩ := c
  obtain ⟨d, hd⟩ := d
  apply List.zipWith_append
  rw [ha, hc]

@[path]
lemma Fun
  [Add α]
-- given
  (a c : Fin n → α)
  (b d : Fin m → α) :
-- imply
  a ++ b + (c ++ d) = a + c ++ (b + d) := by
-- proof
  funext i
  change Fin.append a b i + Fin.append c d i = Fin.append (a + c) (b + d) i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp


-- created on 2026-08-23
-- updated on 2026-11-29
