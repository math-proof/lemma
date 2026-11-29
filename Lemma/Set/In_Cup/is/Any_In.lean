import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.In_Cup.is.Any_In)
- [comm](?lemma=Set.In_Cup.is.Any_In)
- [mp](?lemma=Set.In_Cup.is.Any_In)
- [mpr](?lemma=Set.In_Cup.is.Any_In)
-/
@[path, comm, mp, mpr]
private lemma main
  {ι : Sort v}
-- given
  (x : α)
  (s : ι → Set α) :
-- imply
  x ∈ ⋃ i : ι, s i ↔ ∃ i : ι, x ∈ s i :=
-- proof
  Set.mem_iUnion


@[path, comm, mp, mpr]
private lemma double
  {ι : Sort v}
  {κ : ι → Sort u}
-- given
  (x : γ)
  (s : (i : ι) → κ i → Set γ) :
-- imply
  x ∈ ⋃ i, ⋃ j, s i j ↔ ∃ i j, x ∈ s i j :=
-- proof
  Set.mem_iUnion₂


@[path, comm, mp, mpr]
private lemma set
-- given
  (x : α)
  (s : Set ι)
  (f : ι → Set α) :
-- imply
  x ∈ ⋃ i ∈ s, f i ↔ ∃ i ∈ s, x ∈ f i := by
-- proof
  simp


@[path, comm, mp, mpr]
private lemma set₂
  {κ : ι → Type u}
-- given
  (x : γ)
  (s_i : Set ι)
  (s_j : (i : ι) → Set (κ i))
  (f : (i : ι) → κ i → Set γ) :
-- imply
  x ∈ ⋃ i ∈ s_i, ⋃ j ∈ s_j i, f i j ↔ ∃ i ∈ s_i, ∃ j ∈ s_j i, x ∈ f i j := by
-- proof
  simp


-- created on 2025-07-29
-- updated on 2026-10-26
