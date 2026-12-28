module
public import Mathlib
public import Mathlib.NumberTheory.NumberField.Basic
public import Def.Combinatorics.Young.LittlewoodRichardson.Part6
public import Theorem.Combinatorics.Young.LittlewoodRichardson
public import Instance.Fintype.Tableau
public import Instance.Decidable.IsSemistandard
public import Theorem.v1.Atlas.LieGroups.code.SyzygiesKoszul.Part2
@[expose] public section


namespace NumberField.Ideal

section

variable (K : Type*) [Field K] [NumberField K]

/-- `Fintype` for the rational primes bounded by `M`. -/
noncomputable instance instFintypePrimeBounds (M : ℕ) :
    Fintype {p : ℕ // p.Prime ∧ p ≤ M} := by
  have hfin : {p : ℕ | p.Prime ∧ p ≤ M}.Finite :=
    (Finset.range (M + 1)).finite_toSet.subset fun p hp =>
      Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hp.2))
  exact hfin.fintype

end

end NumberField.Ideal

open Finset Function BigOperators Polynomial MvPolynomial

namespace AlgebraicCombinatorics

variable {R : Type*} [CommRing R]

variable {N : ℕ}

/-- The type of non-Yamanouchi semistandard tableaux is finite. -/
noncomputable instance nonYamanouchiTableau_fintype (lam mu nu : Fin N → ℕ) :
    Fintype {T : Tableau lam mu // IsSemistandard T ∧ ¬IsYamanouchi nu T} := by
  have h : Set.Finite {T : Tableau lam mu | IsSemistandard T ∧ ¬IsYamanouchi nu T} := by
    apply Set.Finite.subset (Set.toFinite (Set.univ : Set (Tableau lam mu)))
    intro T _
    exact Set.mem_univ T
  exact Set.Finite.fintype h

end AlgebraicCombinatorics

namespace AlgebraicCombinatorics

variable {R : Type*} [CommRing R]

variable {N : ℕ}

/-- The type of Yamanouchi tableaux of a given shape is finite. -/
noncomputable instance yamanouchiTableau_fintype (lam mu nu : Fin N → ℕ) :
    Fintype {T : Tableau lam mu // IsYamanouchi nu T} := by
  have h : Set.Finite {T : Tableau lam mu | IsYamanouchi nu T} := by
    apply Set.Finite.subset (Set.toFinite (Set.univ : Set (Tableau lam mu)))
    intro T _
    exact Set.mem_univ T
  exact Set.Finite.fintype h

end AlgebraicCombinatorics

namespace AlgebraicCombinatorics

variable {R : Type*} [CommRing R]

variable {N : ℕ}

/-- The type of semistandard tableaux of a given shape is finite. -/
noncomputable instance semistandardTableau_fintype (lam mu : Fin N → ℕ) :
    Fintype {T : Tableau lam mu // IsSemistandard T} :=
  Fintype.subtype (Finset.univ.filter IsSemistandard) (by simp)

end AlgebraicCombinatorics

section HilbertHelpers

variable {n}

/-- Finitely supported functions of fixed degree form a finite type. -/
noncomputable instance fintypeFinsuppDegreeEq' (d : ℕ) :
    Fintype {s : Fin n →₀ ℕ | Finsupp.degree s = d} :=
  Fintype.ofFinset ((Finset.univ : Finset (Fin n)).finsuppAntidiag d)
    (fun f => mem_finsuppAntidiag_univ_iff_degree' f)

end HilbertHelpers
