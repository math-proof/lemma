import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.Analysis.MeasureTheory.Section_1_2_0.Part2
open BoundedInterval


/--
[tsum_volume_finset_eq](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_2_0.lean)
-/
@[path]
private lemma main
  {S : Finset (Box d)}
  [NeZero (d : ℕ)] :
-- imply
  let S_list := S.toList
  let zero_box : Box d := ⟨fun i => if i.val = 0 then ∅ else BoundedInterval.Icc 0 0⟩
  let S_seq (n : ℕ) : Box d :=
    if h : n < S_list.length then S_list.get ⟨n, h⟩ else zero_box
  ∑' n, (S_seq n).volume.toEReal = (∑ B ∈ S, |B|ᵥ).toEReal :=
-- proof
  tsum_volume_finset_eq (Nat.pos_of_ne_zero (NeZero.ne' d)) S


-- created on 2026-10-22
-- updated on 2026-12-30
