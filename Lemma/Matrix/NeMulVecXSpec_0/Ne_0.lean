import Def.Dynamics.LinearTD
open Matrix


@[path]
private lemma main
  [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {d : ℕ}
  {s : LinearTDSpec S d}
  {z : Fin d → ℝ}
-- given
  (h : z ≠ 0) :
-- imply
  s.X *ᵥ z ≠ 0 := by
-- proof
  intro hX
  apply h
  funext i
  refine Fintype.linearIndependent_iff.1 s.hx z ?_ i
  funext t
  simpa [mulVec, dotProduct, LinearTDSpec.X, mul_comm] using congrFun hX t


-- created on 2026-09-26
-- updated on 2026-12-11
