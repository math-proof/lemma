module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.SetFamily.UniformHypergraph
open SetFamily
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isUniform_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SetFamily/UniformHypergraph.lean)
-/
@[path]
private lemma main
  {H : Finset (Finset V)}
  {r : ℕ} :
-- imply
  IsUniform H r ↔ ∀ e ∈ H, e.card = r :=
-- proof
  Iff.rfl


/--
[isUniform_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SetFamily/UniformHypergraph.lean)
-/
public abbrev SetFamily.isUniform_iff := @_root_.main



/--
[containsSubgraph_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SetFamily/UniformHypergraph.lean)
-/
@[path]
private lemma containsSubgraph_iff_path
  [DecidableEq V]
  {H : Finset (Finset V)}
  {m k : ℕ} :
-- imply
  ContainsSubgraph H m k ↔
      ∃ S : Finset V, S.card = m ∧ k ≤ (H.filter fun e => e ⊆ S).card :=
-- proof
  Iff.rfl


-- created on 2026-10-20
-- updated on 2026-12-30