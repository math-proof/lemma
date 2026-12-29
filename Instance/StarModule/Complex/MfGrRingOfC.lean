module
public import Theorem.v1.Atlas.TensorCategories.code.MultifusionSemisimple
public import Instance.Ring.MfGrRingOfC
public import Instance.SMul.Complex.MfGrRingOfC
public import Instance.Module.Complex.MfGrRingOfC
public import Instance.StarRing.MfGrRingOfC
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

/-- Compatibility of star and scalar multiplication: `star (c • a) = (conj c) • star a`. -/
instance instStarModule : StarModule ℂ (MfGrRingOfC M) where
  star_smul c a := by
    apply mfGrRingOfC_ext; funext k
    show M.mfGrStarC (fun k => c * a.coeff k) k =
         (starRingEnd ℂ c) * M.mfGrStarC a.coeff k
    unfold mfGrStarC
    simp [map_mul]


end MfGrRingOfC
end
end MultifusionRingDef
