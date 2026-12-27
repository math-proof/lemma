module
public import Instance.Bialgebra.Type.SweedlerH4
@[expose] public section


namespace SweedlerH4

section

variable {k : Type*} [Field k]

/-- `SweedlerH4 k` is a `k`-Hopf algebra structure, with antipode given by `antipodeLM`. -/
noncomputable instance : HopfAlgebraStruct k (SweedlerH4 k) where
  toBialgebra := instBialgebra
  antipode := antipodeLM

end

end SweedlerH4
