module

public import Mathlib
public import Theorem.Analysis.Section_11_1.Part12
public import Theorem.Analysis.Section_11_1
public import Instance.DecidableEq.BoundedInterval
public import Theorem.Analysis.Section_11_1.Part2
public import Instance.Inter.BoundedInterval
public import Instance.Analysis.Section_11_1
public import Instance.Membership.Real.BoundedInterval
public import Structure.Analysis.Section_11_1
public import Instance.Membership.BoundedInterval.PartitionI
public import Instance.Bot.PartitionI
public import Theorem.Analysis.Section_11_1.Part6
public import Theorem.Analysis.Section_11_1.Part7
public import Instance.LE.PartitionI
public import Instance.Max.PartitionI
public import Abbrev.Analysis.Section_11_2

/-!
# Analysis I, Section 11.2: Piecewise constant functions

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- Piecewise constant functions.
- The piecewise constant integral.

-/

public section


namespace Chapter11

open BoundedInterval

theorem Constant.eq {X Y:Type} {f: X → Y} [Nonempty Y] (h: Constant f) (x:X) :
  f x = constant_value f := by simp [constant_value, h]; apply h.choose_spec

theorem Constant.of_const {X Y:Type} {f:X → Y} {c:Y} (h: ∀ x, f x = c) :
  Constant f := by use c

theorem Constant.const_eq {X Y:Type} {f:X → Y} [hX: Nonempty X] [Nonempty Y] {c:Y} (h: ∀ x, f x = c) :
  constant_value f = c := by rw [←eq (of_const h) hX.some, h hX.some]

theorem Constant.of_subsingleton {X Y:Type} [hs: Subsingleton X] [hY: Nonempty Y] {f:X → Y} :
  Constant f := by
  by_cases h:Nonempty X
  . use f h.some; intros; congr; exact hs.elim _ h.some
  simp at h; exact ⟨ hY.some, h.elim ⟩

end Chapter11
