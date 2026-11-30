module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ProbabilisticMethodsInCombinatorics.code.Chapter2.HamiltonTournaments.Part2
open Finset Fintype SzeleTournament
public section


/--
[n_sub_one_le_card_edgeset](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter2/HamiltonTournaments.lean)
-/
@[path]
private lemma main
  {n : ℕ} :
-- imply
  n - 1 ≤ Fintype.card (EdgeSet n) := by
-- proof
  have hinj : Function.Injective (fun k : Fin (n - 1) =>
    (⟨(⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩), by
      exact Fin.mk_lt_mk.mpr (by omega)⟩ : EdgeSet n)) := by
    intro a b hab
    apply Fin.ext
    exact congrArg (fun x => (x : EdgeSet n).val.1.val) hab
  have := Fintype.card_le_of_injective _ hinj
  rwa [Fintype.card_fin] at this


lemma SzeleTournament.n_sub_one_le_card_edgeset
  {n : ℕ} :
-- imply
  n - 1 ≤ Fintype.card (EdgeSet n) :=
-- proof
  main


-- created on 2026-10-23
