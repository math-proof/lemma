module
public import Mathlib.RingTheory.HopfAlgebra.Basic
@[expose] public section


/-- The `k`-linear map on `V` given by scalar multiplication by an element `h : H` (used to
build the right-dual `H`-action on `V^*`). -/
noncomputable def HopfAlgebra.rightDualSMulMap {k : Type*} [CommSemiring k] {H : Type*}
    [Semiring H] [Algebra k H] [HopfAlgebra k H] {V : Type*} [AddCommGroup V] [Module k V]
    [Module H V] [SMulCommClass k H V] (h : H) : V →ₗ[k] V := {
  toFun v := h • v
  map_add' := smul_add h
  map_smul' r v := by
    dsimp
    haveI : SMulCommClass H k V := SMulCommClass.symm k H V
    rw [smul_comm]
}
