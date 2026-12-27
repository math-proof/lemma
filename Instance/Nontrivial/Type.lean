module
public import Mathlib
@[expose] public section
open scoped Quaternion


section

variable {k : Type*} [Field k] (a b : k) (ha : a ≠ 0) (hb : b ≠ 0)

/-- Every quaternion algebra `ℍ[k, a, b]` is nontrivial. -/
instance quatAlg_nontrivial {k : Type*} [Field k] (a b : k) :
    Nontrivial ℍ[k, a, b] :=
  ⟨⟨0, 1, by simp⟩⟩

end
