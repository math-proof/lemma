module
public import Mathlib.CategoryTheory.Monoidal.Bimod
@[expose] public section


namespace CategoryTheory

/-- An `A`-`B`-bimodule in a monoidal category `C` is a triple `(M, p, q)` consisting of an
object `M ∈ C`, a left `A`-action `p : A ⊗ M → M`, and a right `B`-action `q : M ⊗ B → M`
that commute appropriately. Implemented via Mathlib's `Bimod A B`. -/
abbrev Definition_2_9_24_BimoduleInMonoidalCategory {C : Type u} [Category.{v} C] [MonoidalCategory C] (A B : Mon C) : Type (max u v) := Bimod A B

/-- Abbreviation for an `A`-`B`-bimodule object in `C`, identified with Mathlib's `Bimod A B`. -/
abbrev BimoduleObj {C : Type u} [Category.{v} C] [MonoidalCategory C] (A B : Mon C) : Type (max u v) := Bimod A B

/-- An `A`-`B`-bimodule in a monoidal category `C` is a triple `(M, p, q)` where `M ∈ C`,
`p : A ⊗ M → M` makes `M` a left `A`-module, `q : M ⊗ B → M` makes `M` a right `B`-module,
and the two actions commute. -/
abbrev Definition_2_9_24_Bimodule {C : Type u} [Category.{v} C] [MonoidalCategory C] (A B : Mon C) : Type (max u v) := Bimod A B

end CategoryTheory
