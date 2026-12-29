module
public import Theorem.v1.Atlas.TensorCategories.code.MultifusionSemisimple
public import Instance.Ring.MfGrRingOfC
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
open Finset Complex

@[expose] public section

namespace MultifusionRingDef

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (M : MultifusionRingDef ι)

noncomputable section

namespace MfGrRingOfC

variable {M : MultifusionRingDef ι}

private lemma mfGrRingOfC_ext {a b : MfGrRingOfC M} (h : a.coeff = b.coeff) : a = b := by
  cases a; cases b; simp at h ⊢; exact h

/-- Coordinate-wise `ℂ`-scalar multiplication on `MfGrRingOfC M`. -/
instance instSMulComplex : SMul ℂ (MfGrRingOfC M) :=
  ⟨fun c a => ⟨fun k => c * a.coeff k⟩⟩


end MfGrRingOfC
end
end MultifusionRingDef
