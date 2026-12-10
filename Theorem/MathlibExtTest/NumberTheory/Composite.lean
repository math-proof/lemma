/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/NumberTheory/Composite.lean -/
module

public import Def.NumberTheory.Composite
public import Lemma.Nat.Composite

public section

example : Nat.IsComposite 4 := by
  change 1 < 4 ∧ ¬ Nat.Prime 4
  exact ⟨by decide, by decide⟩

example : ¬ Nat.IsComposite 0 := by
  intro h
  have hlt := Nat.Composite.one_lt h
  omega

example : ¬ Nat.IsComposite 1 := by
  intro h
  have hlt := Nat.Composite.one_lt h
  omega

example : ¬ Nat.IsComposite 2 := by
  intro h
  have hnp := Nat.Composite h
  exact hnp (by decide)

example : ¬ Nat.IsComposite 7 := by
  intro h
  have hnp := Nat.Composite h
  exact hnp (by decide)

example (h : Nat.IsComposite 4) : 1 < 4 :=
  Nat.Composite.one_lt h

example (h : Nat.IsComposite 4) : ¬ Nat.Prime 4 :=
  Nat.Composite h

