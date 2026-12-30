module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.CompleteGesselWord
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isCompleteGesselWord_iff_balance_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/CompleteGesselWord.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {w : List (GesselAlphabet n)} :
-- imply
  IsCompleteGesselWord n w ↔
    IsGesselWord n w ∧ ∀ i : Fin n, gesselBalance n w (i.val + 1) = 0 := by
-- proof
  constructor
  · rintro ⟨hg, hcount⟩
    refine ⟨hg, fun i => ?_⟩
    have hi := hcount i
    unfold gesselBalance
    omega
  · rintro ⟨hg, hbalance⟩
    refine ⟨hg, fun i => ?_⟩
    have hi := hbalance i
    unfold gesselBalance at hi
    omega


-- created on 2026-10-20
-- updated on 2026-12-30