import Lemma.Bool.Ne.is.NotEq
import Lemma.Nat.Ge.Ge.Ge
import Lemma.Nat.LeAdd_1.of.Lt
import Lemma.Nat.Lt.is.Le.Ne
import Lemma.Finset.Le.In_Ico
import Lemma.Finset.Lt.In_Ico
import Lemma.Finset.NotIn.In_SDiff
import Lemma.Finset.In.In_SDiff
import Lemma.Finset.In_SDiff.is.In.NotIn
import Lemma.Finset.In_Ico.is.Le.Lt
import Instance.Data.Int.Integers
open Nat Bool Finset


@[path]
private lemma main
-- given
  (i n : ℕ) :
-- imply
  Finset.Ico (i + 1) n = Finset.Ico i n \ {i} := by
-- proof
  apply Finset.ext
  intro t
  constructor
  ·
    intro h_t
    have h_i := Le.In_Ico h_t
    rw [In_SDiff.is.In.NotIn]
    constructor
    ·
      rw [In_Ico.is.Le.Lt]
      constructor
      ·
        apply Ge.Ge.Ge h_i
        simp
      ·
        apply Lt.In_Ico h_t
    ·
      simp
      linarith
  ·
    intro h_t
    have h_in := In.In_SDiff h_t
    rw [In_Ico.is.Le.Lt]
    constructor
    .
      apply LeAdd_1.of.Lt
      have h_i := Le.In_Ico h_in
      apply Lt.of.Le.Ne h_i
      symm
      have h_ne := NotIn.In_SDiff h_t
      simp at h_ne
      apply Ne.of.NotEq h_ne
    .
      apply Lt.In_Ico h_in


-- created on 2025-12-16
-- updated on 2027-01-01
