module
public import Initialize.Tactic.Attr.Basic
public import Def.GroupTheory.GroupGrowth


public abbrev Group.Generators.growth_zero
  [Group G]
  {P : Group.Generators G ι} :
-- imply
  P.growth 0 = 1 := by
-- proof
  show Nat.card {g : G // P.wordLength g ≤ 0} = 1
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨1, by simp⟩⟩⟩
  rw [P.wordLength_eq_zero_iff.mp (Nat.le_zero.mp a.2),
    P.wordLength_eq_zero_iff.mp (Nat.le_zero.mp b.2)]

public abbrev Group.Generators.growth_pos
  [Group G] [Finite G]
  {P : Group.Generators G ι}
  {n : ℕ} :
-- imply
  P.growth n > 0 := by
-- proof
  show 0 < Nat.card {g : G // P.wordLength g ≤ n}
  exact Finite.card_pos_iff.mpr
    ⟨⟨1, by rw [P.wordLength_one]; exact Nat.zero_le n⟩⟩

public abbrev Group.Generators.growth_le_card
  [Group G] [Finite G]
  {P : Group.Generators G ι}
  {n : ℕ} :
-- imply
  P.growth n ≤ Nat.card G := by
-- proof
  show Nat.card {g : G // P.wordLength g ≤ n} ≤ Nat.card G
  exact Finite.card_subtype_le _

public abbrev Group.Generators.hasPolynomialGrowth_of_finite
  [Group G] [Finite G]
  {P : Group.Generators G ι} :
-- imply
  P.HasPolynomialGrowth := by
-- proof
  refine ⟨fun _ => inferInstance, Nat.card G, 0, fun n => ?_⟩
  simpa using Group.Generators.growth_le_card (P := P) (n := n)

public abbrev Group.Generators.growth_pos_of_finite
  [Group G]
  {P : Group.Generators G ι}
  {n : ℕ}
-- given
  (hfin : ∀ n, Finite {g : G // P.wordLength g ≤ n}) :
-- imply
  P.growth n > 0 := by
-- proof
  show 0 < Nat.card {g : G // P.wordLength g ≤ n}
  have : P.wordLength 1 ≤ n := by
    rw [P.wordLength_one]
    exact Nat.zero_le n
  exact @Finite.card_pos _ (hfin n) ⟨⟨1, this⟩⟩

public abbrev Group.Generators.HasPolynomialGrowth.growth_pos
  [Group G]
  {P : Group.Generators G ι}
  {n : ℕ}
-- given
  (h : P.HasPolynomialGrowth) :
-- imply
  P.growth n > 0 :=
-- proof
  Group.Generators.growth_pos_of_finite (P := P) (n := n) h.1


/--
[growth_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/GroupGrowth.lean)
-/
@[path]
private lemma main
  [Group G]
  {P : Group.Generators G ι} :
-- imply
  P.growth 0 = 1 :=
-- proof
  Group.Generators.growth_zero (P := P)

/--
[growth_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/GroupGrowth.lean)
-/
@[path]
private lemma growth_pos
  [Group G] [Finite G]
  {P : Group.Generators G ι}
  {n : ℕ} :
-- imply
  P.growth n > 0 :=
-- proof
  Group.Generators.growth_pos (P := P) (n := n)

/--
[growth_le_card](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/GroupGrowth.lean)
-/
@[path]
private lemma growth_le_card
  [Group G] [Finite G]
  {P : Group.Generators G ι}
  {n : ℕ} :
-- imply
  P.growth n ≤ Nat.card G :=
-- proof
  Group.Generators.growth_le_card (P := P) (n := n)

/--
[hasPolynomialGrowth_of_finite](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/GroupGrowth.lean)
-/
@[path]
private lemma hasPolynomialGrowth_of_finite
  [Group G] [Finite G]
  {P : Group.Generators G ι} :
-- imply
  P.HasPolynomialGrowth :=
-- proof
  Group.Generators.hasPolynomialGrowth_of_finite (P := P)

/--
[growth_pos_of_finite](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/GroupGrowth.lean)
-/
@[path]
private lemma growth_pos_of_finite
  [Group G]
  {P : Group.Generators G ι}
  {n : ℕ}
-- given
  (hfin : ∀ n, Finite {g : G // P.wordLength g ≤ n}) :
-- imply
  P.growth n > 0 :=
-- proof
  Group.Generators.growth_pos_of_finite (P := P) (n := n) hfin

/--
[HasPolynomialGrowth.growth_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/GroupTheory/GroupGrowth.lean)
-/
@[path]
private lemma hasPolynomialGrowth_growth_pos
  [Group G]
  {P : Group.Generators G ι}
  {n : ℕ}
-- given
  (h : P.HasPolynomialGrowth) :
-- imply
  P.growth n > 0 :=
-- proof
  Group.Generators.HasPolynomialGrowth.growth_pos (P := P) (n := n) h


-- created on 2026-10-20
-- updated on 2026-12-13
