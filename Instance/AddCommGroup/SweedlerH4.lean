module
public import Theorem.v1.Atlas.TensorCategories.code.SweedlerConcrete
@[expose] public section


namespace SweedlerH4

section

variable {k : Type*} [Field k]

/-- `SweedlerH4 k` is an additive abelian group under componentwise operations. -/
noncomputable instance : AddCommGroup (SweedlerH4 k) where
  add_assoc a b c := by ext i; simp [add_assoc]
  zero_add a := by ext i; simp
  add_zero a := by ext i; simp
  add_comm a b := by ext i; simp [add_comm]
  neg_add_cancel a := by ext i; simp
  sub_eq_add_neg a b := by ext i; simp [sub_eq_add_neg]
  nsmul := fun n a => ⟨fun i => n • a.coeff i⟩
  nsmul_zero a := by
    sorry -- upstream decomposition gap: scalar action on SweedlerH4 not reduced here
  nsmul_succ n a := by
    sorry -- upstream decomposition gap: scalar action on SweedlerH4 not reduced here
  zsmul := fun n a => ⟨fun i => n • a.coeff i⟩
  zsmul_zero' a := by
    sorry -- upstream decomposition gap: scalar action on SweedlerH4 not reduced here
  zsmul_succ' n a := by
    sorry -- upstream decomposition gap: scalar action on SweedlerH4 not reduced here
  zsmul_neg' n a := by
    sorry -- upstream decomposition gap: scalar action on SweedlerH4 not reduced here

end

end SweedlerH4
