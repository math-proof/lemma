module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.SimpleGraph.Ramsey
open SimpleGraph
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[graphRamsey_eq_sInf](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Ramsey.lean)
-/
@[path]
private lemma main
  {s t : ℕ} :
-- imply
  graphRamsey s t = sInf {N : ℕ | classicalRamsey s t N} :=
-- proof
  rfl


/--
[graphRamsey_eq_sInf](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Ramsey.lean)
-/
public abbrev SimpleGraph.graphRamsey_eq_sInf := @_root_.main


/--
[graphPairRamsey_eq_sInf](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Ramsey.lean)
-/
@[path]
private lemma graphPairRamsey_eq_sInf_path
  [Fintype α] [Fintype β]
  {G : SimpleGraph α}
  {H : SimpleGraph β} :
-- imply
  graphPairRamsey G H =
      sInf {n : ℕ | ∀ C : SimpleGraph (Fin n), G.IsContained C ∨ H.IsContained Cᶜ} :=
-- proof
  rfl


-- created on 2026-10-20
-- updated on 2026-12-30