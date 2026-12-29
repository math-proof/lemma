module

public import Mathlib
public import Abbrev.Analysis.Section_8_1.Part3

@[expose] public section

/-!
# Analysis I, Section 8.1: Countability

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Custom notions for "equal cardinality", "countable", and "at most countable".  Note that Mathlib's
{name}`Countable` typeclass corresponds to what we call "at most countable" in this text.
- Countability of the integers and rationals.

Note that as the Chapter 3 set theory has been deprecated, we will not re-use relevant constructions from that theory here, replacing them with Mathlib counterparts instead.

-/


namespace Chapter8

theorem Nat.min_spec {X : Set ℕ} (hX : X.Nonempty) : min X ∈ X ∧ ∀ n ∈ X, min X ≤ n := by
  simp [hX, min]; exact (exists_unique_min hX).exists.choose_spec

theorem Nat.min_eq {X : Set ℕ} (hX : X.Nonempty) {a:ℕ} (ha : a ∈ X ∧ ∀ n ∈ X, a ≤ n) : min X = a :=
  (exists_unique_min hX).unique (min_spec hX) ha

@[simp]
theorem Nat.min_empty : min ∅ = 0 := by simp [Nat.min]

open Classical in
/-- Equivalence with Mathlib's {name}`Nat.find` method -/
theorem Nat.min_eq_find {X : Set ℕ} (hX : X.Nonempty) : min X = Nat.find hX := by
  apply min_eq hX
  exact ⟨Nat.find_spec hX, fun n hn => Nat.find_min' hX hn⟩

theorem Nat.countable_of_infinite (X : Set ℕ) [Infinite X] : CountablyInfinite X := by
  exact (CountablyInfinite.iff' X).mpr ⟨inferInstance, inferInstance⟩

/-- Corollary 8.1.6 -/
theorem Nat.atMostCountable_subset (X: Set ℕ) : AtMostCountable X := by
  obtain _ | _ := finite_or_infinite X
  . tauto
  simp [AtMostCountable, countable_of_infinite]

theorem AtMostCountable.subset' {A: Type} {X Y: Set A} (hX: AtMostCountable X) (hY: Y ⊆ X) : AtMostCountable Y := by
  exact (AtMostCountable.iff Y).mpr (Set.Countable.mono hY ((AtMostCountable.iff X).mp hX))

theorem CountablyInfinite.union {A : Type} {X Y : Set A} (hX : CountablyInfinite X)
    (hY : CountablyInfinite Y) : CountablyInfinite (X ∪ Y : Set A) := by
  have h : X.Infinite := Set.infinite_coe_iff.mp hX.toInfinite
  exact (CountablyInfinite.iff' _).mpr
    ⟨Set.Countable.union hX.toCountable hY.toCountable,
      Set.infinite_coe_iff.mpr (h.mono Set.subset_union_left)⟩

/-- Corollary 8.1.11 -/
theorem Int.countablyInfinite : CountablyInfinite ℤ := by
  -- This proof is written to follow the structure of the original text.
  have h1 : CountablyInfinite {n:ℤ | n ≥ 0} := by
    rw [CountablyInfinite.iff_image_inj]
    use ⟨ (↑·:ℕ → ℤ), by intro _ _ _; simp_all ⟩
    ext n; simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_univ, true_and]
    constructor
    . intro h
      use n.toNat
      change (n.toNat : ℤ) = n
      exact Int.toNat_of_nonneg h
    rintro ⟨k, rfl⟩
    exact Int.natCast_nonneg k
  have h2 : CountablyInfinite {n:ℤ | n ≤ 0} := by
    rw [CountablyInfinite.iff_image_inj]
    use ⟨ (-↑·:ℕ → ℤ), by intro _ _ _; simp_all ⟩
    ext n; simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_univ, true_and]
    constructor
    . intro h
      use (-n).toNat
      change (-↑((-n).toNat)) = n
      rw [Int.toNat_of_nonneg (neg_nonneg.mpr h)]
      simp
    rintro ⟨k, rfl⟩
    exact neg_nonpos.mpr (Int.natCast_nonneg k)
  have : CountablyInfinite (.univ : Set ℤ) := by
    convert h1.union h2; ext; simp; omega
  rwa [←CountablyInfinite.equiv (.univ _)]

/-- Corollary 8.1.13 -/
theorem CountablyInfinite.prod_nat : CountablyInfinite (ℕ × ℕ) := by
  exact (CountablyInfinite.iff' _).mpr ⟨inferInstance, inferInstance⟩

end Chapter8
