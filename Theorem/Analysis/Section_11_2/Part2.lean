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
public import Abbrev.Chapter11.Prop.SetReal.FunctionRealS
public import Abbrev.Chapter11.Real.SetReal.FunctionRealS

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

theorem ConstantOn.eq {f: ℝ → ℝ} {X: Set ℝ} (h: ConstantOn f X) {x:ℝ} (hx: x ∈ X) :
  f x = constant_value_on f X := by
  rw [constant_value_on, constant_value, dif_pos h]
  exact h.choose_spec ⟨x, hx⟩

theorem ConstantOn.of_const {f:ℝ → ℝ} {X: Set ℝ} {c:ℝ} (h: ∀ x ∈ X, f x = c) :
  ConstantOn f X := ⟨ c, by grind ⟩

theorem ConstantOn.of_const' (c:ℝ) (X:Set ℝ): ConstantOn (fun _ ↦ c) X := of_const (c := c) (by simp)

theorem ConstantOn.const_eq {f:ℝ → ℝ} {X: Set ℝ} (hX: X.Nonempty) {c:ℝ} (h: ∀ x ∈ X, f x = c) :
  constant_value_on f X = c := by
    rw [←eq (of_const h) hX.some_mem, h _ hX.some_mem]

theorem ConstantOn.congr {f g: ℝ → ℝ} {X: Set ℝ} (h: ∀ x ∈ X, f x = g x) : ConstantOn f X ↔ ConstantOn g X := by
  simp_rw [ConstantOn, iff_iff_eq]; congr; grind

theorem ConstantOn.congr' {f g: ℝ → ℝ} {X: Set ℝ} (hf: ConstantOn f X) (h: ∀ x ∈ X, f x = g x) : ConstantOn g X := (congr h).mp hf

theorem ConstantOn.of_subsingleton {f: ℝ → ℝ} {X: Set ℝ} [Subsingleton X] :
  ConstantOn f X := by
  by_cases hn : X.Nonempty
  · exact ⟨f hn.some, fun x => congrArg (fun y : X => f y) (Subsingleton.elim x ⟨_, hn.some_mem⟩)⟩
  · exact ⟨0, fun x => (hn ⟨x.val, x.property⟩).elim⟩

theorem constant_value_on_congr {f g: ℝ → ℝ} {X: Set ℝ} (h: ∀ x ∈ X, f x = g x) :
  constant_value_on f X = constant_value_on g X := by
  simp [constant_value_on]; congr; grind

end Chapter11
