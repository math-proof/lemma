module

public import Mathlib.Algebra.BigOperators.Finprod
public import Class.Algebra.BigOperators.Reduced

@[expose] public section

/--
Sum over the first index using the finite support of the input. An input
with infinitely many nonzero values gives zero. For a matrix, support is
the set of nonzero rows, and a finite sum of rows is computed pointwise.
-/
noncomputable def Function.sum {α β : Type*} [AddCommMonoid β] (v : α → β) : β :=
  ∑ᶠ a, v a

/--
Product over the first index using the finite support of the input. An input
with infinitely many non-one values gives one. For a matrix, support is
the set of non-one rows, and a finite product of rows is computed pointwise.
-/
noncomputable def Function.finprod {α β : Type*} [CommMonoid β] (v : α → β) : β :=
  ∏ᶠ a, v a

/--
Supremum over the first index of a function. An empty index type gives
the least value of the codomain. Function-valued codomains use pointwise suprema.
-/
def Function.sup {α β : Type*} [Fintype α] [SemilatticeSup β] [OrderBot β]
    (v : α → β) : β :=
  Finset.univ.sup v

/--
Maximum over a finite nonempty first index. In a join-semilattice this is
the join of the values. For a matrix it gives the column maxima pointwise.
-/
def Function.max {α β : Type*} [Fintype α] [Nonempty α] [SemilatticeSup β]
    (v : α → β) : β :=
  Finset.univ.sup' Finset.univ_nonempty v

/-- `v.max' = max_b v b` for a vector, and the row maxima (over the last axis) for a matrix (py `ReducedMax`). -/
def Function.max' {α β δ : Type*} [Function.ReduceMax (α → β) δ] (v : α → β) : δ :=
  Function.ReduceMax.reduce v
