module
public import Initialize.Tactic.Attr.Basic
public import Def.GroupTheory.GHarmonic
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open scoped Pointwise


public abbrev IsGHarmonic.intro
  [Group G]
  {n : ℕ}
  {a : Fin n → ℕ}
  {U : Fin n → Subgroup G}
  {g : Fin n → G}
-- given
  (hpos : ∀ i : Fin n, a[i] > 0)
  (hidx : ∀ i : Fin n, U[i].index = a[i])
  (hdisj : Set.PairwiseDisjoint Set.univ (fun i : Fin n => g[i] • (↑U[i] : Set G))) :
-- imply
  IsGHarmonic G a :=
-- proof
  ⟨hpos, U, g, hidx, hdisj⟩

public abbrev IsGHarmonic.pos
  [Group G]
  {n : ℕ}
  {a : Fin n → ℕ}
  {i : Fin n}
-- given
  (h : IsGHarmonic G a) :
-- imply
  a[i] > 0 :=
-- proof
  h.1 i

public abbrev IsGHarmonic.witnesses
  [Group G]
  {n : ℕ}
  {a : Fin n → ℕ}
-- given
  (h : IsGHarmonic G a) :
-- imply
  ∃ (U : Fin n → Subgroup G) (g : Fin n → G),
    (∀ i : Fin n, U[i].index = a[i]) ∧
    Set.PairwiseDisjoint Set.univ (fun i : Fin n => g[i] • (↑U[i] : Set G)) :=
-- proof
  h.2

public abbrev isGHarmonic_iff
  [Group G]
  {n : ℕ}
  {a : Fin n → ℕ} :
-- imply
  IsGHarmonic G a ↔
    (∀ i : Fin n, a[i] > 0) ∧
    ∃ (U : Fin n → Subgroup G) (g : Fin n → G),
    (∀ i : Fin n, U[i].index = a[i]) ∧
    Set.PairwiseDisjoint Set.univ (fun i : Fin n => g[i] • (↑U[i] : Set G)) :=
-- proof
  Iff.rfl

public abbrev isGHarmonic_empty
  [Group G] :
-- imply
  IsGHarmonic G (n := 0) Fin.elim0 := by
-- proof
  refine ⟨fun i => Fin.elim0 i, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
  intro i _ j _ hij
  exact (hij (Subsingleton.elim i j)).elim

public abbrev isGHarmonic_singleton_one
  [Group G] :
-- imply
  IsGHarmonic G (n := 1) (fun _ => 1) := by
-- proof
  refine ⟨fun _ => Nat.zero_lt_one, fun _ => ⊤, fun _ => 1, fun i => ?_, ?_⟩
  · exact Subgroup.index_top
  ·
    intro i _ j _ hij
    exact (hij (Subsingleton.elim i j)).elim

public abbrev not_isGHarmonic_of_zero
  [Group G]
  {n : ℕ}
  {a : Fin n → ℕ}
  {i : Fin n}
-- given
  (h0 : a[i] = 0) :
-- imply
  ¬ IsGHarmonic G a := by
-- proof
  intro h
  exact Nat.lt_irrefl 0 (h0 ▸ h.pos (i := i))


/--
[IsGHarmonic.intro](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/GHarmonic.lean)
-/
@[path]
private lemma main
  [Group G]
  {n : ℕ}
  {a : Fin n → ℕ}
  {U : Fin n → Subgroup G}
  {g : Fin n → G}
-- given
  (hpos : ∀ i : Fin n, a[i] > 0)
  (hidx : ∀ i : Fin n, U[i].index = a[i])
  (hdisj : Set.PairwiseDisjoint Set.univ (fun i : Fin n => g[i] • (↑U[i] : Set G))) :
-- imply
  IsGHarmonic G a :=
-- proof
  IsGHarmonic.intro (hpos := hpos) (hidx := hidx) (hdisj := hdisj)

/--
[IsGHarmonic.pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/GHarmonic.lean)
-/
@[path]
private lemma pos
  [Group G]
  {n : ℕ}
  {a : Fin n → ℕ}
  {i : Fin n}
-- given
  (h : IsGHarmonic G a) :
-- imply
  a[i] > 0 :=
-- proof
  IsGHarmonic.pos (i := i) h

/--
[IsGHarmonic.witnesses](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/GHarmonic.lean)
-/
@[path]
private lemma witnesses
  [Group G]
  {n : ℕ}
  {a : Fin n → ℕ}
-- given
  (h : IsGHarmonic G a) :
-- imply
  ∃ (U : Fin n → Subgroup G) (g : Fin n → G),
    (∀ i : Fin n, U[i].index = a[i]) ∧
    Set.PairwiseDisjoint Set.univ (fun i : Fin n => g[i] • (↑U[i] : Set G)) :=
-- proof
  h.2

/--
[isGHarmonic_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/GHarmonic.lean)
-/
@[path]
private lemma iff
  [Group G]
  {n : ℕ}
  {a : Fin n → ℕ} :
-- imply
  IsGHarmonic G a ↔
    (∀ i : Fin n, a[i] > 0) ∧
    ∃ (U : Fin n → Subgroup G) (g : Fin n → G),
    (∀ i : Fin n, U[i].index = a[i]) ∧
    Set.PairwiseDisjoint Set.univ (fun i : Fin n => g[i] • (↑U[i] : Set G)) :=
-- proof
  isGHarmonic_iff

/--
[isGHarmonic_empty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/GHarmonic.lean)
-/
@[path]
private lemma empty
  [Group G] :
-- imply
  IsGHarmonic G (n := 0) Fin.elim0 :=
-- proof
  isGHarmonic_empty

/--
[isGHarmonic_singleton_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/GHarmonic.lean)
-/
@[path]
private lemma singleton_one
  [Group G] :
-- imply
  IsGHarmonic G (n := 1) (fun _ => 1) :=
-- proof
  isGHarmonic_singleton_one

/--
[not_isGHarmonic_of_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/GHarmonic.lean)
-/
@[path]
private lemma not_of_zero
  [Group G]
  {n : ℕ}
  {a : Fin n → ℕ}
  {i : Fin n}
-- given
  (h0 : a[i] = 0) :
-- imply
  ¬ IsGHarmonic G a :=
-- proof
  not_isGHarmonic_of_zero (i := i) h0


-- created on 2026-10-20
-- updated on 2026-12-13
