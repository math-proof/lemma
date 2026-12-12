import Lemma.Matrix.NegDefAsymmK
import Lemma.Matrix.NeMulVecXSpec_0.Ne_0
import Initialize.Tactic.Attr.Basic
open Matrix


@[path]
private lemma main
  [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {d : ℕ}
  {s : LinearTDSpec S d} :
-- imply
  NegDefAsymm s.A := by
-- proof
  refine ⟨⟨fun z hz => ?_⟩⟩
  have hK := (Matrix.NegDefAsymmK (MRP := s.toFiniteMRP)).nd.pd _ (NeMulVecXSpec_0.Ne_0 (s := s) hz)
  rw [neg_mulVec, dotProduct_neg] at hK
  rwa [show s.A = Matrix.transpose s.X * s.K * s.X by simp only [LinearTDSpec.A, FiniteMRP.K, Matrix.mul_assoc], neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_neg,
    dotProduct_mulVec, vecMul_transpose]


-- created on 2026-09-26
-- updated on 2026-12-11
