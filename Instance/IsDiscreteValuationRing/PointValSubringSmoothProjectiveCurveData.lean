module
public import Mathlib
public import Def.v1.Atlas.ArithmeticGeometry.code.MorphismsCurves
public import Abbrev.v1.Atlas.ArithmeticGeometry.code.RegularLocalRings
public import Lemma.Scheme.Atlas.v1.ArithmeticGeometry.code.RegularLocalRings
public import Def.v1.Atlas.ArithmeticGeometry.code.CurveTheory.Part8
@[expose] public section

noncomputable section

open Module IsDiscreteValuationRing

namespace ArithmeticGeometry.FunctionField_k

namespace SmoothProjectiveCurveData

noncomputable instance pointValSubring_isDVR
    {k K : Type u} [Field k] [Field K] [Algebra k K] {n : ℕ} (C : SmoothProjectiveCurveData k K n) (p : C.P) :
    IsDiscreteValuationRing (FunctionField_k.SmoothProjectiveCurveData.pointValSubring C p) := by
  have : IsDomain (FunctionField_k.SmoothProjectiveCurveData.pointValSubring C p) :=
    Subring.instIsDomainSubtypeMem _
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (RingEquiv.ofBijective
      ((algebraMap (C.R p) K).codRestrict
        (FunctionField_k.SmoothProjectiveCurveData.pointValSubring C p).toSubring
        (fun r => ⟨r, rfl⟩))
      ⟨fun _ _ h => IsFractionRing.injective (C.R p) K (Subtype.ext_iff.mp h),
       fun ⟨_, r, rfl⟩ => ⟨r, rfl⟩⟩)

end SmoothProjectiveCurveData

end ArithmeticGeometry.FunctionField_k

public alias _root_.ArithmeticGeometry.SmoothProjectiveCurveData.pointValSubring_isDVR :=
  ArithmeticGeometry.FunctionField_k.SmoothProjectiveCurveData.pointValSubring_isDVR
