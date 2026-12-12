import Def.Dynamics.MarkovSamples
import Lemma.Measure.GetMeasurablePiLE.AdaptedOnSamplePath
import Lemma.Real.AdaptedOnSamplePath.IteratesOfResidual
open MeasureTheory Iterates Random Real Measure


@[path]
private lemma main
  [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {d i m : ℕ}
  {s : Skeleton S d}
  {g : (ℕ → S × S) → S × S}
-- given
  (h₀ : i ≤ m)
  (h₁ : Measurable[Filtration.piLE m] g) :
-- imply
  Measurable[Filtration.piLE m] (fun ω => s.G (s.x i ω) (g ω)) := by
-- proof
  have hx := (GetMeasurablePiLE.AdaptedOnSamplePath (AdaptedOnSamplePath.IteratesOfResidual s.hx) i).mono (Filtration.piLE.mono h₀) le_rfl
  exact (s.hFm.comp (hx.prodMk h₁)).sub hx


-- created on 2026-09-26
-- updated on 2026-11-17
