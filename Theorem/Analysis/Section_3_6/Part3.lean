module
public import Mathlib
public import Abbrev.Analysis.Section_3_3_api
public import Abbrev.Analysis.Section_3_1_api
public import Abbrev.Analysis.Section_3_2_api
public import Theorem.Analysis.Section_3_4.Part8
public import Theorem.Analysis.Section_3_5.Part11
public import Abbrev.Set.Set.Function
public import Theorem.Analysis.Section_3_6.Part2
public import Abbrev.Set.Prop


public section

/-!
# Analysis I, Section 3.6: Cardinality of sets

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Cardinality of a set
- Finite and infinite sets
- Connections with Mathlib equivalents

After this section, these notions will be deprecated in favor of their Mathlib equivalents.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/
namespace Chapter3

export SetTheory (Set Object nat)

variable [SetTheory]

/-- Theorem 3.6.12 -/
theorem SetTheory.Set.nat_infinite : infinite nat := by
  rintro ⟨n, hn⟩
  obtain ⟨f, hf⟩ := (has_card_iff nat n).mp hn
  let e := nat_equiv.trans ((Equiv.ofBijective f hf).trans (Fin.Fin_equiv_Fin n))
  have : Finite ℕ := Finite.of_injective e e.injective
  exact not_finite ℕ

end Chapter3
