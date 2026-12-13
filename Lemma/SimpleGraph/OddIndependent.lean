module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.SimpleGraph.OddIndependent
open SimpleGraph


public abbrev SimpleGraph.IsOddIndependent.isIndepSet
  {G : SimpleGraph V}
  {S : Set V}
-- given
  (h : G.IsOddIndependent S) :
-- imply
  G.IsIndepSet S :=
-- proof
  h.1

public abbrev SimpleGraph.IsOddIndependent.finite_inter
  {G : SimpleGraph V}
  {S : Set V}
  {v : V}
-- given
  (h : G.IsOddIndependent S)
  (hv : v ∉ S) :
-- imply
  (G.neighborSet v ∩ S).Finite :=
-- proof
  (h.2 v hv).1

public abbrev SimpleGraph.IsOddIndependent.empty_or_odd
  {G : SimpleGraph V}
  {S : Set V}
  {v : V}
-- given
  (h : G.IsOddIndependent S)
  (hv : v ∉ S) :
-- imply
  (G.neighborSet v ∩ S) = ∅ ∨ Odd (G.neighborSet v ∩ S).ncard :=
-- proof
  (h.2 v hv).2

public abbrev SimpleGraph.isOddIndependent_empty
  {G : SimpleGraph V} :
-- imply
  G.IsOddIndependent ∅ := by
-- proof
  refine ⟨fun u hu => absurd hu (Set.notMem_empty u), fun v _ => ?_⟩
  rw [Set.inter_empty]
  exact ⟨Set.finite_empty, Or.inl rfl⟩

public abbrev SimpleGraph.isOddIndependent_singleton
  {G : SimpleGraph V}
  {a : V} :
-- imply
  G.IsOddIndependent {a} := by
-- proof
  constructor
  ·
    intro u hu w hw hne
    rw [Set.mem_singleton_iff] at hu hw
    exact absurd (hu.trans hw.symm) hne
  ·
    intro v _
    refine ⟨Set.Finite.subset (Set.finite_singleton a) Set.inter_subset_right, ?_⟩
    obtain ha | ha := Classical.em (a ∈ G.neighborSet v)
    ·
      right
      have heq : G.neighborSet v ∩ {a} = {a} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · exact fun hx => hx.2
        ·
          intro hx
          subst x
          exact ⟨ha, rfl⟩
      simp only [heq, Set.ncard_singleton]
      exact odd_one
    ·
      left
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨hxv, rfl⟩
      exact ha hxv


/--
[IsOddIndependent.isIndepSet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/OddIndependent.lean)
-/
@[path]
private lemma main
  {G : SimpleGraph V}
  {S : Set V}
-- given
  (h : G.IsOddIndependent S) :
-- imply
  G.IsIndepSet S :=
-- proof
  SimpleGraph.IsOddIndependent.isIndepSet h

/--
[IsOddIndependent.finite_inter](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/OddIndependent.lean)
-/
@[path]
private lemma finite_inter
  {G : SimpleGraph V}
  {S : Set V}
  {v : V}
-- given
  (h : G.IsOddIndependent S)
  (hv : v ∉ S) :
-- imply
  (G.neighborSet v ∩ S).Finite :=
-- proof
  SimpleGraph.IsOddIndependent.finite_inter h hv

/--
[IsOddIndependent.empty_or_odd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/OddIndependent.lean)
-/
@[path]
private lemma empty_or_odd
  {G : SimpleGraph V}
  {S : Set V}
  {v : V}
-- given
  (h : G.IsOddIndependent S)
  (hv : v ∉ S) :
-- imply
  (G.neighborSet v ∩ S) = ∅ ∨ Odd (G.neighborSet v ∩ S).ncard :=
-- proof
  SimpleGraph.IsOddIndependent.empty_or_odd h hv

/--
[isOddIndependent_empty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/OddIndependent.lean)
-/
@[path]
private lemma isOddIndependent_empty
  {G : SimpleGraph V} :
-- imply
  G.IsOddIndependent ∅ :=
-- proof
  SimpleGraph.isOddIndependent_empty

/--
[isOddIndependent_singleton](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/OddIndependent.lean)
-/
@[path]
private lemma isOddIndependent_singleton
  {G : SimpleGraph V}
  {a : V} :
-- imply
  G.IsOddIndependent {a} :=
-- proof
  SimpleGraph.isOddIndependent_singleton (G := G) (a := a)


-- created on 2026-10-20
-- updated on 2026-12-13
