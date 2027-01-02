module
public import Mathlib.Algebra.Lie.Semisimple.Basic
@[expose] public section


def TwoSidedIdeal.toSubmoduleR {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (J : TwoSidedIdeal A) : Submodule R A where
  carrier := (J : Set A)
  add_mem' ha hb := J.add_mem ha hb
  zero_mem' := J.zero_mem
  smul_mem' r a ha := by rw [Algebra.smul_def]; exact J.mul_mem_left _ _ ha
