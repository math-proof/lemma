import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Def.Dynamics.MarkovDecisionProcess.Part5
import Instance.Dynamics.MdpHistory
import Abbrev.MDPSpec.TypeMax


@[path]
private lemma main
  {S : Type*} {A : Type*}
  {h : Hist S A}
-- given
  (h₀ : h.length = 0) :
-- imply
  ∃ s, h = Hist.init s := by
-- proof
  cases h with
  | init s =>
    exact ⟨s, rfl⟩
  | foll _ _ _ =>
    simp [Hist.length] at h₀


-- created on 2026-09-26
