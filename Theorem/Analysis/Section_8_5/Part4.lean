module
import all Def.Analysis.Section_8_5
public import Mathlib
public import Theorem.Analysis.Section_8_4
public import Theorem.Analysis.Section_8_5.Part3
public import Abbrev.Chapter8.Prop.Type.Set
set_option doc.verso.suggestions false


public section

/-!
# Analysis I, Section 8.5: Ordered sets

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Review of {name}`PartialOrder`, {name}`LinearOrder`, and {name}`WellFoundedLT`, with some API.
- Strong induction.
- Zorn's lemma.

-/
namespace Chapter8

theorem IsStrictUpperBound.iff' {X:Type} [PartialOrder X] (A:Set X) (x:X) :
  IsStrictUpperBound A x ↔ x ∈ upperBounds A \ A := by
  simp [IsStrictUpperBound, IsUpperBound.iff]

theorem IsMin.iff_lowerbound {X:Type} [PartialOrder X] {Y: Set X} (hY: IsTotal Y) (x₀ : X) : (∃ hx₀ : x₀ ∈ Y, IsMin (⟨ x₀, hx₀ ⟩:Y)) ↔ x₀ ∈ Y ∧ ∀ x ∈ Y, x₀ ≤ x := by
  constructor
  . rintro ⟨ hx₀, hmin ⟩; simp [IsMin, hx₀] at *
    peel hmin with x hx _; specialize hY ⟨ _, hx ⟩ ⟨ _, hx₀ ⟩; aesop
  intro h; use h.1; simp [IsMin]; aesop

theorem IsMin.iff_lowerbound' {X:Type} [PartialOrder X] {Y: Set X} (hY: IsTotal Y) : (∃ x₀ : Y, IsMin x₀) ↔ ∃ x₀, x₀ ∈ Y ∧ ∀ x ∈ Y, x₀ ≤ x := by
  constructor
  . intro ⟨ ⟨ x₀, hx₀ ⟩, hmin ⟩
    have : ∃ (hx₀ : x₀ ∈ Y), IsMin (⟨ _, hx₀ ⟩:Y) := by use hx₀
    rw [iff_lowerbound hY x₀] at this; use x₀
  intro ⟨ x₀, hx₀, hmin ⟩; choose hx₀ _ using (iff_lowerbound hY x₀).mpr ⟨ hx₀, hmin ⟩; use ⟨ _, hx₀ ⟩

theorem PNat.divOrder_exists :
    ∃ (h₀ : PartialOrder PNat), h₀.le = (fun x y ↦ ∃ n, y = n * x) :=
  by
    refine ⟨{ le := fun x y => ∃ n, y = n * x
              lt := fun x y => (∃ n, y = n * x) ∧ ¬ ∃ n, x = n * y
              lt_iff_le_not_ge := fun _ _ => Iff.rfl
              le_refl := fun x => ⟨1, (one_mul x).symm⟩
              le_trans := ?_
              le_antisymm := ?_ }, rfl⟩
    · rintro x y z ⟨m, rfl⟩ ⟨n, rfl⟩
      exact ⟨n * m, (mul_assoc n m x).symm⟩
    · rintro x y ⟨m, hm⟩ ⟨n, hn⟩
      apply Subtype.ext
      apply Nat.dvd_antisymm
      · exact ⟨m, by rw [hm, mul_comm]; rfl⟩
      · exact ⟨n, by rw [hn, mul_comm]; rfl⟩

end Chapter8
