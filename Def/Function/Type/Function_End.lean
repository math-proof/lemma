module
public import Mathlib.Algebra.Lie.Semisimple.Basic
@[expose] public section


noncomputable def idealToSubmoduleEvalAtV {R A M : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module R M] (act : A →ₐ[R] Module.End R M) (v : M) : A →ₗ[R] M where
  toFun u := act u v
  map_add' x y := by simp [map_add, LinearMap.add_apply]
  map_smul' r x := by
    simp only [RingHom.id_apply]
    show act (r • x) v = r • (act x v)
    rw [Algebra.smul_def, map_mul]
    simp [AlgHom.commutes]
