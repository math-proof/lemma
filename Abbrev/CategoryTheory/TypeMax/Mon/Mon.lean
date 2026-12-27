module
public import Mathlib.CategoryTheory.Monoidal.Bimod
@[expose] public section


namespace CategoryTheory

/-- An `A`-`B`-bimodule in a monoidal category `C` is a triple `(M, p, q)` consisting of an
object `M ∈ C`, a left `A`-action `p : A ⊗ M → M`, and a right `B`-action `q : M ⊗ B → M`
that commute appropriately. Implemented via Mathlib's `Bimod A B`. -/
abbrev Definition_2_9_24_BimoduleInMonoidalCategory {C : Type u} [Category.{v} C] [MonoidalCategory C] (A B : Mon C) : Type (max u v) := Bimod A B

end CategoryTheory
