import Lemma.Bool.Function.Eq_ToNat
open Bool


@[path]
private lemma main
  [Decidable p]
  [Decidable q]
-- given
  (h : Bool.toNat p = Bool.toNat q) :
-- imply
  p ↔ q := by
-- proof
  constructor
  ·
    apply Function.Eq_ToNat h
  ·
    apply Function.Eq_ToNat h.symm


-- created on 2018-03-22
-- updated on 2026-12-15
