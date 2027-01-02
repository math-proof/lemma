module
public import Instance.Module.Complex.MfGrRingOfC
@[expose] public section


/-- The trace mfGrTraceC packaged as a ℂ-linear map MfGrRingOfC M →ₗ[ℂ] ℂ. -/
def MultifusionRingDef.MfGrRingOfC.mfTraceLinMap {ι : Type*} [DecidableEq ι] [Fintype ι]
    {M : MultifusionRingDef ι} : MfGrRingOfC M →ₗ[ℂ] ℂ where
  toFun a := M.mfGrTraceC a.coeff
  map_add' a b := by
    show M.mfGrTraceC (fun k => a.coeff k + b.coeff k) = M.mfGrTraceC a.coeff + M.mfGrTraceC b.coeff
    unfold mfGrTraceC; rw [Finset.sum_add_distrib]
  map_smul' c a := by
    change M.mfGrTraceC (fun k => c * a.coeff k) = c * M.mfGrTraceC a.coeff
    unfold mfGrTraceC; rw [Finset.mul_sum]
