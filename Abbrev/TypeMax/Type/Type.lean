module
public import Mathlib.RingTheory.Bialgebra.Basic
@[expose] public section


/-- A bialgebra over `R` is an algebra equipped with a compatible coalgebra structure. -/
abbrev IsBialgebra.{u,v} (R : Type u) (H : Type v) [CommSemiring R] [Semiring H] :=
  Bialgebra R H

/-- Definition 1.21.2: An algebra `H` with comultiplication `Δ` and counit `ε` satisfying
the bialgebra axioms is called a *bialgebra*. -/
abbrev Definition_1_21_2.{u,v} (R : Type u) (H : Type v) [CommSemiring R] [Semiring H] :=
  Bialgebra R H
