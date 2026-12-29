module
public import Theorem.v1.Atlas.TensorCategories.code.MultifusionSemisimple
public import Instance.Ring.MfGrRingOfC
public import Instance.SMul.Complex.MfGrRingOfC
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

/-- `MfGrRingOfC M` as a `ℂ`-module with coordinate-wise scalar multiplication. -/
instance instModule : Module ℂ (MfGrRingOfC M) where
  smul_zero c := by
    apply mfGrRingOfC_ext; funext k
    change c * (0 : MfGrRingOfC M).coeff k = 0
    simp
  smul_add c a b := by
    apply mfGrRingOfC_ext; funext k
    change c * (a + b).coeff k = c * a.coeff k + c * b.coeff k
    simp [mul_add]
  add_smul c d a := by
    apply mfGrRingOfC_ext; funext k
    change (c + d) * a.coeff k = c * a.coeff k + d * a.coeff k
    ring
  zero_smul a := by
    apply mfGrRingOfC_ext; funext k
    change (0 : ℂ) * a.coeff k = 0
    simp
  one_smul a := by
    apply mfGrRingOfC_ext; funext k
    change (1 : ℂ) * a.coeff k = a.coeff k
    simp
  mul_smul c d a := by
    apply mfGrRingOfC_ext; funext k
    change (c * d) * a.coeff k = c * (d * a.coeff k)
    ring


end MfGrRingOfC
end
end MultifusionRingDef
