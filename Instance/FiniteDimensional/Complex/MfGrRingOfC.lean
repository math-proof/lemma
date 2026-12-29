module
public import Theorem.v1.Atlas.TensorCategories.code.MultifusionSemisimple
public import Instance.Ring.MfGrRingOfC
public import Instance.SMul.Complex.MfGrRingOfC
public import Instance.Module.Complex.MfGrRingOfC
public import Instance.StarRing.MfGrRingOfC
public import Instance.StarModule.Complex.MfGrRingOfC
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

/-- The complexified multifusion Grothendieck ring `MfGrRingOfC M` is finite-dimensional
over `ℂ`, with dimension at most `|ι|`. -/
instance instFiniteDimensional : FiniteDimensional ℂ (MfGrRingOfC M) := by
  apply FiniteDimensional.of_surjective
    (show (ι → ℂ) →ₗ[ℂ] MfGrRingOfC M from
      { toFun := fun f => ⟨f⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun c f => rfl })
    (fun ⟨f⟩ => ⟨f, rfl⟩)


end MfGrRingOfC
end
end MultifusionRingDef
