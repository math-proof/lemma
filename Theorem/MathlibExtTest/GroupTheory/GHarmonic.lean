/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/GroupTheory/GHarmonic.lean -/
module

public import Def.GroupTheory.GHarmonic
public import Lemma.Set.IsGHarmonicG.of.PairwiseDisjoint.All_EqIndex.All_Gt_0
public import Mathlib.Algebra.Group.TypeTags.Finite
open Set
open scoped Pointwise

public section

-- The empty tuple is `G`-harmonic.
example (G : Type*) [Group G] : IsGHarmonic G (n := 0) Fin.elim0 :=
  isGHarmonic_empty

-- A positive singleton is `G`-harmonic.
example (G : Type*) [Group G] : IsGHarmonic G (n := 1) (fun _ => 1) :=
  isGHarmonic_singleton_one

-- A singleton with a zero entry is rejected through positivity.
example (G : Type*) [Group G] : ¬ IsGHarmonic G (n := 1) (fun _ => 0) := by
  exact not_isGHarmonic_of_zero (i := 0) rfl

-- The positivity projection fires on the singleton witness.
example (G : Type*) [Group G] (h : IsGHarmonic G (n := 1) (fun _ => 1)) :
    0 < (fun _ => 1) (0 : Fin 1) :=
  h.pos (i := 0)

-- The witnesses projection exposes subgroups and representatives.
example (G : Type*) [Group G] (h : IsGHarmonic G (n := 1) (fun _ => 1)) :
    ∃ (U : Fin 1 → Subgroup G) (g : Fin 1 → G),
      (∀ i, (U i).index = (fun _ => 1) i) ∧
        Set.PairwiseDisjoint Set.univ (fun i => g i • (↑(U i) : Set G)) :=
  h.witnesses

-- Two distinct cosets of `⊥` in `Multiplicative (Fin 2)` are disjoint.
example : IsGHarmonic (Multiplicative (Fin 2)) (n := 2) (fun _ => 2) := by
  refine IsGHarmonic.intro (U := fun _ => ⊥)
    (g := fun i => Multiplicative.ofAdd i) (fun _ => Nat.zero_lt_two) (fun i => ?_) ?_
  ·
    change (⊥ : Subgroup (Multiplicative (Fin 2))).index = 2
    rw [Subgroup.index_bot, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, Fintype.card_fin]
  ·
    intro i _ j _ hij
    change Disjoint
      (Multiplicative.ofAdd i • ({1} : Set (Multiplicative (Fin 2))))
      (Multiplicative.ofAdd j • {1})
    simp only [Set.smul_set_singleton, smul_eq_mul, mul_one]
    exact Set.disjoint_singleton.mpr hij

