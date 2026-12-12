import Def.Probability.Expectation
import Instance.Probability.SymbolicProbability
open MeasureTheory


/--
Change of variables: Expectation.ofRV of an observable equals the Bochner integral of the composition.
-/
@[path]
private lemma main
  [NormedAddCommGroup ℰ] [NormedSpace ℝ ℰ] [CompleteSpace ℰ]
  [MeasurableSpace Ω] [MeasurableSpace α]
  {π : Measure Ω} {x : Ω → α} [PSpace π x]
  {f : α → ℰ}
-- given
  (h₀ : AEStronglyMeasurable f (π.map x)) :
-- imply
  Expectation.ofRV π x f = ∫ ω, f (x ω) ∂π := by
-- proof
  simp only [Expectation.ofRV]
  apply integral_map PSpace.aemeasurable h₀


-- created on 2026-10-17
-- updated on 2026-12-12
