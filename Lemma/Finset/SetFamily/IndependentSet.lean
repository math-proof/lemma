module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.SetFamily.IndependentSet
open SetFamily


/--
[isIndependent_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SetFamily/IndependentSet.lean)
-/
@[path]
private lemma main
  {H : Finset (Finset V)}
  {I : Finset V} :
-- imply
  IsIndependent H I ↔ ∀ e ∈ H, ¬ e ⊆ I :=
-- proof
  Iff.rfl

/--
[isIndependent_empty_hypergraph](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SetFamily/IndependentSet.lean)
-/
@[path]
private lemma empty_hypergraph_aux
  {I : Finset V} :
-- imply
  IsIndependent (∅ : Finset (Finset V)) I := by
-- proof
  simp [IsIndependent]

/--
[isIndependent_of_subset](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SetFamily/IndependentSet.lean)
-/
@[path]
private lemma of_subset_aux
  {H : Finset (Finset V)}
  {I J : Finset V}
-- given
  (h : IsIndependent H I)
  (hJI : J ⊆ I) :
-- imply
  IsIndependent H J := by
-- proof
  intro e he hsub
  exact h e he (hsub.trans hJI)

/--
[isIndependent_empty_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SetFamily/IndependentSet.lean)
-/
@[path]
private lemma empty_iff_aux
  {H : Finset (Finset V)} :
-- imply
  IsIndependent H ∅ ↔ ∀ e ∈ H, e.Nonempty := by
-- proof
  simp [IsIndependent, Finset.subset_empty, Finset.nonempty_iff_ne_empty]

/--
[uniform_of_isSteinerTripleSystem](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SetFamily/IndependentSet.lean)
-/
@[path]
private lemma uniform_aux
  {H : Finset (Finset V)}
-- given
  (h : IsSteinerTripleSystem H) :
-- imply
  IsUniform H 3 :=
-- proof
  h.1

/--
[pairCover_of_isSteinerTripleSystem](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SetFamily/IndependentSet.lean)
-/
@[path]
private lemma pair_cover_aux
  {H : Finset (Finset V)}
-- given
  (h : IsSteinerTripleSystem H) :
-- imply
  ∀ u v : V, u ≠ v → ∃! e : Finset V, e ∈ H ∧ u ∈ e ∧ v ∈ e :=
-- proof
  h.2

/--
[existsUnique_mem_singleton](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SetFamily/IndependentSet.lean)
-/
@[path]
private lemma exists_unique_aux
  {t : Finset V}
  {P : Finset V → Prop}
-- given
  (hP : P t) :
-- imply
  ∃! e : Finset V, e ∈ ({t} : Finset (Finset V)) ∧ P e :=
-- proof
  ⟨t, ⟨Finset.mem_singleton_self t, hP⟩,
    fun _ he => Finset.mem_singleton.mp he.1⟩


-- created on 2026-10-20
-- updated on 2026-12-05
