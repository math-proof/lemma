import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Def.Dynamics.MarkovDecisionProcess.Part5
import Instance.Dynamics.MdpHistory
import Abbrev.MDPSpec.TypeMax


@[path]
private lemma main
  {S : Type*} {A : Type*} [Fintype S] [Fintype A]
  {h : Hist S A}
  {t : ℕ} :
-- imply
  h ∈ Hist.historiesHorizon S A t ↔ h.length = t := by
-- proof
  induction t generalizing h with
  | zero =>
    cases h with
    | init s =>
      simp [Hist.historiesHorizon, Hist.length]
    | foll _ _ _ =>
      simp [Hist.historiesHorizon, Hist.length]
  | succ t ih =>
    cases h with
    | init s =>
      simp [Hist.historiesHorizon, Hist.length]
    | foll h a s =>
      simp [Hist.historiesHorizon, Hist.length, ih]


-- created on 2026-09-26
